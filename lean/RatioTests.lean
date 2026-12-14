import WireGeometry

/- Real ratios are determined by strict comparisons of integer multiples, including a zero numerator. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)


lemma ratio_order {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d)
    (h : ∀ m n : ℕ, m*a < n*b → m*c ≤ n*d) : c*b ≤ a*d := by
  apply Tariff.slope (c:=d*b)
  intro m
  let n := ⌊(m:ℝ)*a/b⌋₊
  have k : (n:ℝ) ≤ m*a/b := Nat.floor_le (by positivity)
  have l : m*a/b < n+1 := Nat.lt_floor_add_one _
  have t := h m (n+1) (by rw [Nat.cast_succ];exact (div_lt_iff₀ hb).mp l)
  rw [Nat.cast_succ] at t
  linarith only [mul_le_mul_of_nonneg_right t hb.le,
    mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mp k) hd]

lemma ratio_eq {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ m n : ℕ, m*a < n*b → m*c ≤ n*d)
    (k : ∀ m n : ℕ, m*b < n*a → m*d ≤ n*c) : c*b = a*d := by
  refine le_antisymm (ratio_order ha hb hd h) ?_
  rcases ha.eq_or_lt with e|t
  · rw [← e,zero_mul];exact mul_nonneg hc hb.le
  simpa only [mul_comm d a,mul_comm b c] using ratio_order hb.le t hc k

end
end Ledger
