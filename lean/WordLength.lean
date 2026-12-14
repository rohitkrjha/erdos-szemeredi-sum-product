import Mathlib

/- Choose an integer length and enough layers by rounding once.
The natural logarithm of the length, with the tested letter
included, lies between x and 2x. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace WordLength
noncomputable section
open Real (exp log)

structure Length (x : ℝ) (m N : ℕ) : Prop where
  pos : 0 < m
  height : 0 < N
  below : x ≤ log (↑m+1)
  above : log (↑m+1) ≤ 2*x
  room : log N ≤ 4*x
  slots : x*(↑m+1)+1 < N

theorem choose {x : ℝ} (hx : 2 ≤ x) : ∃ m N : ℕ, Length x m N := by
  let m := ⌈exp x⌉₊
  have hm : exp x ≤ m := Nat.le_ceil _
  have hm' : (m:ℝ) < exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have h : x+1 ≤ (m:ℝ) := (Real.add_one_le_exp _).trans hm
  have hi : x ≤ log (↑m+1) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr (by linarith)
  have hu : log (↑m+1) ≤ 2*x := by
    rw [Real.log_le_iff_le_exp (by positivity),two_mul,Real.exp_add]
    have he : 3 ≤ exp x := by linarith [Real.add_one_le_exp x]
    nlinarith [sq_nonneg (exp x-3)]
  refine ⟨m,(m+1)^2,Nat.ceil_pos.mpr (Real.exp_pos _),by positivity,hi,hu,?_,?_⟩
  · rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_pow,Nat.cast_ofNat]
    linarith only [hu]
  rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  nlinarith

end
end WordLength
