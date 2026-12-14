import SquareNetwork

/- A shared dyadic denominator for a coefficient multiplying a cleared integer array. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Dyad
noncomputable section
open Classical
open Real (log exp)

variable {b c m h n : ℕ} {x : ℝ} {d : ℕ}

lemma cleared_coefficient (hx : |x| ≤ box b) (hd : 0 < d) (hb : (d:ℝ) ≤ box c)
    (e : m+c+h+b+1 ≤ n) : ∃ z : ℤ, |(z:ℝ)| ≤ box (n+n) ∧
    ∀ y : ℝ, |y| ≤ box h → Close m (x*y) (z*(d*y)/box n) := by
  have l : (1:ℝ) ≤ d := by exact_mod_cast hd
  have p : (0:ℝ) < d := zero_lt_one.trans_le l
  have g : |x/(d:ℝ)| ≤ box b := by
    rw [abs_div,abs_of_pos p]
    exact (div_le_self (abs_nonneg _) l).trans hx
  obtain ⟨u,hs,k⟩ := round _ (m+c+h) g
  obtain ⟨q,z,hz⟩ := hs.mono e
  refine ⟨z,?_,fun y hy => ⟨0,?_⟩⟩
  · rw [← hz,abs_mul,abs_of_pos (pos n),add]
    exact mul_le_mul_of_nonneg_left q (pos n).le
  have v := mul_le_mul (mul_le_mul k (show |(d:ℝ)| ≤ box c by rwa [abs_of_pos p])
    (abs_nonneg _) (inv_pos.mpr (pos _)).le) hy (abs_nonneg _) (by have := pos (m+c+h);have := pos c;positivity)
  rw [Int.cast_zero,mul_zero,sub_zero,← hz,
    show x*y - box n*u*(d*y)/box n = (x/d-u)*d*y by have := pos n;field_simp,abs_mul,abs_mul]
  refine v.trans_eq ?_
  rw [add,add]
  have := pos m
  have := pos c
  have := pos h
  field_simp


end
end Dyad
