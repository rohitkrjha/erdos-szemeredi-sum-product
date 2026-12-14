import LayerPowers

/- Changing the sites at which a price reads an array. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {I : Type 1} {S R : Type} {U V : Pack S} {x y : Tile S}
    {w : I → Tariff S} {c e : I → ℝ} {μ : I → ℝ} {γ a b : ℝ} {n m k l : ℕ}

lemma Board.send_power {X : Type} (P : Board S X) (u : S → R) (n : ℕ) :
    (P.map u).pow n = (P.pow n).map u := by
  ext s x y
  exact ⟨fun h t ht i => h i t ht,fun h i t ht => h t ht i⟩

lemma Tariff.val_pull {X : Type} [Finite X] (q : Tariff R) (u : S → R)
    (P : Board S X) (x : X → ℤ) : (q.pull u).val P x = q.val (P.map u) x := by
  by_cases h : x = 0
  · simp [h]
  rw [Tariff.live _ _ h,Tariff.live _ _ h,Tariff.pull_cost]
  rfl

lemma Shred.send {v : I → Tariff R} (f : S → R)
    (h : Shred (fun i => (v i).pull f) μ γ x c a n) :
    Shred v μ γ (Tile.send f x) c a n := by
  obtain ⟨U,rfl,u,k,t⟩ := h
  refine ⟨U.send f,rfl,u,k,fun d => ?_⟩
  obtain ⟨r⟩ := t d
  refine ⟨⟨r.J,r.small,r.d,r.pos,r.term,r.grade,r.total,?_,r.size⟩⟩
  intro j i
  change (v i).val ((U.B.map f).pow d) (r.term j) ≤ _
  rw [Board.send_power,← Tariff.val_pull]
  exact r.cost j i

lemma Tariff.at_one_site (q : Tariff R) (r : R) (U : Pack S) :
    (q.pull (fun _ : S => r)).cost U = 0 := by
  rw [Tariff.pull_cost]
  apply q.one_site (s:=r)
  rintro z ⟨x,y,h⟩
  exact Classical.byContradiction fun k => h (fun _ e => (k e.symm).elim)

end
end Ledger
