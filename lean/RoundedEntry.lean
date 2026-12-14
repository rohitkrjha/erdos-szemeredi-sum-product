import ShiftBudget

/- Chapter 7. Choose a lift whose error opposes a given linear functional on the secondary coordinates. This will control the mixed terms of squares. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {m l : ℕ} {B δ : ℝ} {T I X : Type} [Fintype T]

abbrev Coef (d : ℕ) := Fin (d+1) → ℤ

def Good (m l : ℕ) (B δ u : ℝ) (a : Coef d) : Prop :=
  |evalZ m a 0 - u| ≤ exp (-B*l) ∧ ∀ i : Fin d, |evalZ m a i.succ| ≤ exp (δ*l)

lemma Errors.round (h : Errors d l m B δ) (u : ℝ) (σ : T → Fin d) (w : T → ℝ) :
    ∃ a : Coef d, Good m l B δ u a ∧ ∑ t, w t * evalZ m a (σ t).succ ≤ 0 := by
  let v : Row d := fun i => if i = 0 then u else 0
  obtain ⟨a,he,hw⟩ := directed (fun t => (σ t).succ) w m v
  refine ⟨a,⟨?_,fun i => ?_⟩,?_⟩
  · simpa [v] using (he 0).trans h.1
  · simpa [v] using (he i.succ).trans (h.2 _)
  simpa [v] using hw

lemma Errors.entry (h : Errors d l m B δ) (u : ℝ) : ∃ a : Coef d, Good m l B δ u a := by
  obtain ⟨a,g,_⟩ := h.round u (fun t : Empty => t.elim) 0
  exact ⟨a,g⟩

lemma Errors.row (h : Errors d l m B δ) (u : ℝ) (σ : T → Fin d) (f g : T → ℝ) :
    ∃ a : Coef d, Good m l B δ u a ∧
      ∑ t, (f t * evalZ m a (σ t).succ + g t)^2 ≤
        exp (δ*l)^2 * (∑ t, (f t)^2) + ∑ t, (g t)^2 := by
  obtain ⟨a,ha,hs⟩ := h.round u σ (fun t => f t * g t)
  refine ⟨a,ha,?_⟩
  refine le_trans ?_ (add_le_of_nonpos_right (show 2 * ∑ t, f t*g t*evalZ m a (σ t).succ ≤ 0 by linarith))
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  have ht := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
    rw [abs_of_pos (Real.exp_pos _)]; exact ha.2 (σ t) :
      |evalZ m a (σ t).succ| ≤ |exp (δ*l)|)) (sq_nonneg (f t))
  linarith only [ht]

end Ledger.Lift

end

