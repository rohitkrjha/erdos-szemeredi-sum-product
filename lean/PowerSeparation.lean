import DirectedRounding

/- Chapter 7. Choose the degree as a square so the logarithmic loss at other real places grows only linearly in its square root. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

lemma rate_points (B δ : ℝ) (hδ : 0 < δ) :
    ∃ (d : ℕ) (r a b : ℝ), 0 < r ∧ 0 < a ∧ 0 < b ∧
    B+1 ≤ r*a ∧ r*b ≤ δ/2 ∧ |pt d 0| ≤ exp (-a) ∧
    ∀ i, |pt d i| ≤ exp b := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (1:ℝ) ((B+1)*32/δ))
  obtain ⟨hk,h⟩ := max_lt_iff.mp hk
  let u : ℝ := k
  have hu : 1 < u := hk
  have hp : 0 < u := by linarith
  let r := δ/(16*u)
  have hr : 0 < r := by unfold r; positivity
  have e : r*(16*u) = δ := div_mul_cancel₀ _ (by positivity)
  have t : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨k*k,r,u*u*log 2,8*u,hr,by positivity,by positivity,?_,?_,?_,?_⟩
  · have a : (B+1)*32 < u*δ := (div_lt_iff₀ hδ).mp h
    have m := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [Real.log_two_gt_d9])
      (show 0 ≤ r*u*u by positivity)
    linarith only [m,congrArg (u * ·) e,a]
  · linarith only [e]
  · refine (tiny _).trans ?_
    rw [Real.exp_neg,← Real.exp_log (show (0:ℝ) < 2^(k*k) by positivity),Real.log_pow,
      Nat.cast_mul]
  intro i
  refine (size i).trans ?_
  rw [Nat.cast_mul]
  change 4*(u*u+1) ≤ exp (8*u)
  have l := Real.add_one_le_exp (4*u)
  have z := pow_le_pow_left₀ (by positivity) l 2
  rw [show 8*u = 4*u+4*u by ring, Real.exp_add]
  nlinarith [sq_nonneg (u-1)]

end Ledger.Lift

end

