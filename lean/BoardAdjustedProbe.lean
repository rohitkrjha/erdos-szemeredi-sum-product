import BoardProbeSizes
import BoardProbeLift

/- The integer congruence and all size estimates use a single
denominator rather than a choice of a different array at each place. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace AdjustedProbe
noncomputable section
open Classical Ledger
open Real (log exp)
open ProbeSizes ProbeLift IntegralCombination Finset ProbeLists
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable (i : Fin N) {e : ℕ} {f : b → ℕ}

lemma rescale (hn : 0 < n) (hf : ∀ j, 0 < f j)
    (hm : 2*ζ*d.H i ≤ e*log (univ.lcm f : ℕ)) (x : Cell d) :
    |(((denom f e:ℚ)⁻¹ : ℚ):ℝ) * (target d i x:ℝ)| ≤ exp (-(3*ζ*d.H i/4)) := by
  have hp : (0:ℝ) < denom f e := Nat.cast_pos.mpr (denom_pos hf e)
  rw [Rat.cast_inv,Rat.cast_natCast,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left (first d i hn x) (inv_pos.mpr hp).le).trans ?_
  rw [← Real.exp_log (inv_pos.mpr hp),← Real.exp_add,Real.log_inv,log_denom,Real.exp_le_exp]
  linarith only [hm]

lemma coarse (hn : 0 < n) (hz : 0 < ζ) (hc : (Fintype.card b:ℝ) ≤ d.H i)
    (c : Coeff f e) (x : Cell d) : |(adj d i c.a x:ℝ)| ≤ exp ((ζ+2)*d.H i) := by
  rw [adj]
  split
  · rw [Rat.cast_mul,Rat.cast_intCast,abs_mul,Rat.cast_sum]
    refine (mul_le_mul (symbol_bound d i hn _) (show _ ≤ exp (d.H i) * exp (d.H i) from ?_) (abs_nonneg _)
      (Real.exp_pos _).le).trans ?_
    · refine (abs_sum_le_sum_abs ..).trans ?_
      refine (sum_le_sum (g:=fun _ => exp (d.H i)) ?_).trans ?_
      · intro j _
        rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_intCast,Rat.cast_intCast,abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (c.abs_le j)).trans (separate d i ..)
      · rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (hc.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
          (Real.exp_pos _).le
    · rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      nlinarith [d.positive i]
  rw [Rat.cast_zero,abs_zero]
  exact (Real.exp_pos _).le

end
end AdjustedProbe
