import HomogeneousPrices

/- The value of a menu occurs on an actual letter. Values can be taken back along arbitrary site maps. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable (p : Tariff S)

lemma attained (A : Menu S) : ∃ x ∈ A.val, p A = p.tile x := by
  suffices h : ∀ D : Finset (Tile S), ∀ B : Menu S, B.val = D →
      ∃ x ∈ B.val, p B = p.tile x from h A.val A rfl
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro B hB
    exact ((nonempty B).ne_empty hB).elim
  | @insert x D _ ih =>
    intro B hB
    by_cases h : D.Nonempty
    · let C : Menu S := ⟨D,h⟩
      obtain ⟨y,hy,ey⟩ := ih C rfl
      have e : B = alt (just x) C := Subtype.ext (by rw [hB,alt_val,just_val];simp [C])
      rw [e,p.either,ey]
      rcases le_total (p (just x)) (p.tile y) with a|a
      · exact ⟨y,Finset.mem_union_right _ hy,max_eq_right a⟩
      exact ⟨x,Finset.mem_union_left _ (Finset.mem_singleton_self _),max_eq_left a⟩
    have e : B = just x := Subtype.ext (by rw [hB,Finset.not_nonempty_iff_eq_empty.mp h];rfl)
    rw [e]
    exact ⟨x,Finset.mem_singleton_self _,rfl⟩

lemma upper (h : ∀ x ∈ A.val, p.tile x ≤ a) : p A ≤ a := by
  obtain ⟨x,hx,e⟩ := p.attained A
  exact e.le.trans (h _ hx)

lemma of_one (h : x ≤ 1) : p.tile x = 0 :=
  le_antisymm ((p.tile_mono h).trans_eq p.tile_one) (p.tile_pos _)

@[simp] lemma pull_tile (u : R → S) (x : Tile R) :
    (p.pull u).tile x = p.tile (Tile.send u x) := by simp [tile]
@[simp] lemma pull_cost (u : R → S) (U : Pack R) :
    (p.pull u).cost U = p.cost (U.send u) := by simp [cost]
@[simp] lemma scale_tile (h : 0 ≤ c) (x : Tile S) :
    (p.scale c h).tile x = c * p.tile x := rfl
@[simp] lemma scale_cost (h : 0 ≤ c) (U : Pack S) :
    (p.scale c h).cost U = c * p.cost U := rfl

lemma equal {q : Tariff S} (h : ∀ U, p.cost U = q.cost U) (A : Menu S) :
    p A = q A := by
  have e (x : Tile S) : p.tile x = q.tile x :=
    Tile.cases x fun U => h U
  exact le_antisymm (p.upper (fun x hx => (e x).le.trans (q.given (Gives.of_mem hx))))
    (q.upper (fun x hx => (e x).ge.trans (p.given (Gives.of_mem hx))))

end
end Ledger.Tariff
