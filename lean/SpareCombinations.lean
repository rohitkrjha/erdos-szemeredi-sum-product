import ExpansionWords

/- Budget for expanding a word of bounded leftover length. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

lemma Menu.Pieces.coordinates (A B : Menu S) : ∃ k : ℕ, Pieces A B (box k) := by
  let t (x : Tile S) := Nat.card x.read.X
  obtain ⟨k,hk⟩ := unbounded ↑(A.val.sup t)
  refine ⟨k,fun U h => ?_⟩
  let W := (Tile.make U).read
  have e : U.Rename W := Tile.make_eq.mp (Tile.make_read _).symm
  let := Fintype.ofFinite W.X
  have l : (Fintype.card W.X:ℝ) ≤ box k := by
    apply le_trans _ hk
    exact_mod_cast (show Fintype.card W.X ≤ A.val.sup t from by
      rw [← Nat.card_eq_fintype_card]
      exact Finset.le_sup (f:=t) h)
  apply Expansion.post (P:=W.B) (f:=W.rat) _ e.take
  refine ⟨W.X,inferInstance,fun i j => W.rat i * if j = i then 1 else 0,l,
    fun i => Built.pure B ((W.B.pure_const _).mul (Board.Pure.one _)),?_⟩
  ext j
  simp

lemma Valid.spare (hd : Valid D A) (B : Menu S) :
    ∃ E, Valid E B ∧ ∃ k : ℕ, ∀ {n : ℕ} {X : Type} [Finite X]
      {P : Board S X} {f : X → ℤ}, Outputs D n P f → Combo E n P f (box (k*n)) := by
  obtain ⟨k,hk⟩ := Menu.Pieces.coordinates A B
  have t : Menu.Pieces A (B^1) (box k) := by simpa only [pow_one] using hk
  obtain ⟨E,hE,w⟩ := Combo.given hd t (by decide) (pos k).le
  refine ⟨E,hE,k,?_⟩
  intro n X _ P f q
  rw [Dyad.mul]
  simpa only [one_mul] using w q

lemma Valid.full (hd : Valid D A) (p : Menu.Pieces A (B^m) r) (hm : 0 < m) (hr : 0 ≤ r)
    (hh : Valid E B) :
    ∃ F, Valid F B ∧ E ⊆ F ∧ ∀ {n : ℕ} {X : Type} [Finite X] {P : Board S X} {f : X → ℤ},
      Outputs D n P f → Combo F (m*n) P f (r^n) := by
  obtain ⟨G,hG,w⟩ := Combo.given hd p hm hr
  exact ⟨E ∪ G,hh.union hG,Finset.subset_union_left,
    fun {_ _ _ _ _} q => (w q).weaken Finset.subset_union_right le_rfl⟩

end
end Ledger
