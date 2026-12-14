import ShiftBudget

/- Chapter 7. A fixed factor and a polynomial number of choices fit any positive exponential allowance once the repetition count is sufficiently large. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

lemma fixed_count {r : ℝ} (h : 0 < r) (c : ℝ) :
    ∀ᶠ l : ℕ in atTop, c ≤ exp (r*l) := by
  filter_upwards [fixed_loss h c] with l hl
  exact hl.trans (by linarith [Real.add_one_le_exp (r*l)])

lemma linear_count {r : ℝ} (h : 0 < r) :
    ∀ᶠ l : ℕ in atTop, (l:ℝ)+1 ≤ exp (r*l) := by
  filter_upwards [fixed_loss (by positivity : 0 < (r/2)^2) 1] with l hl
  have t := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) l)
  have u := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (r/2*l)) 2
  rw [show r*l = r/2*l+r/2*l by ring,Real.exp_add]
  linarith only [u,t,show 0 ≤ r*l by positivity]

lemma polynomial_count {r : ℝ} (h : 0 < r) (c : ℝ) (k : ℕ) :
    ∀ᶠ l : ℕ in atTop, c*((l:ℝ)+1)^k ≤ exp (r*l) := by
  let s := r/((k:ℝ)+1)
  have hs : 0 < s := by unfold s; positivity
  filter_upwards [fixed_count hs c,linear_count hs] with l hc hl
  refine (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hl k) (by positivity)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  have t : s*(k+1) = r := div_mul_cancel₀ _ (by positivity)
  exact le_of_eq (congrArg exp (by linarith only [congrArg (· * (l:ℝ)) t]))

end Ledger.Lift

end

