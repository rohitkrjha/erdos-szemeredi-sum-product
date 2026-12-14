import SliceError

/- Chapter 7. Apply the simultaneous local rounding bound to all layers in a block. The dimension of the real algebra is fixed before the repetition count grows. -/
set_option autoImplicit false
set_option maxHeartbeats 1860000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] [Fintype Y] {f : X → ℤ} {u : X × Y → ℝ}

lemma Slice.round {D : Finset R} {m : ℕ} {B δ : ℝ} (L : Slice g C w n P f)
    (h : Errors d l m B δ) (hw : 0 < w) (hl : l ≤ n)
    (hs : δ*D.card ≤ 1) (hj : (d:ℝ)*Fintype.card L.J ≤ exp l)
    (p : Covers P D) (z : X × Y)
    {v : R → X × Y → ℤ} (t : ∀ s, (P.prod (Q.map i)).At s (v s)) :
    ∃ a : R → X × Y → Coef d, (∀ s, (P.prod (Q.map i)).At s (a s)) ∧
      (∀ s x, Good m l B δ (v s x) (a s x)) ∧
      ∀ j : Fin d, L.Est (realMap a m D j.succ) (saving w n) := by
  have hv (s) : (P.prod (Q.map i)).At s (fun x => (v s x:ℝ)) :=
    fun x y e => congrArg (Int.cast : ℤ → ℝ) (t s x y e)
  obtain ⟨a,ha,e,mk⟩ := h.localMap p z hv L.term _ L.norm
  refine ⟨a,ha,e,fun j t y => (mk j t y).trans ?_⟩
  have q : exp (δ*l)^D.card ≤ exp l := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) l)]
  rw [← mul_assoc (d:ℝ)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul q
    (mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg _)) (by positivity) (by positivity))
    (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_right_comm _ (Fintype.card Y:ℝ),mul_comm _ (Fintype.card Y:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have ww : (l:ℝ) ≤ (w:ℝ)*n := by exact_mod_cast hl.trans (Nat.le_mul_of_pos_left _ hw)
  unfold saving
  linarith only [ww]

end Ledger.Lift

end

