import CrossingProof.DyadicBounds

/- Chapter 8. §8.4. Bound the low sum by absolute values. The complementary sum is the original count minus this small sum, so its bound is independent of all positive shifts. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}

variable [Fintype I]
lemma factor_bounds (B C L u : ℕ) (hB : 0 < B) (hL : 8*B*(C+2) ≤ L)
    (e v : I → ℤ) (x : ℝ)
    (hx : |x| ≤ 2^(C*u)) (hv : ∀ j, |v j| ≤ 2^(C*u)) (hc : Fintype.card I ≤ 2^(C*u))
    (he : x = ∑ j, 2 ^ e j * (v j : ℝ)) :
    |∑ j with 2*e j ≤ -(L:ℤ)*u, (2:ℝ)^e j * (v j : ℝ)|
        ≤ 2^(((C:ℤ)*u+1) - 2*B*(C+2)*u) ∧
    |∑ j with ¬2*e j ≤ -(L:ℤ)*u, (2:ℝ)^e j * (v j : ℝ)|
        ≤ 2^((C:ℤ)*u+1) := by
  have a : 8*(B:ℤ)*(C+2)*u ≤ L*u := by exact_mod_cast Nat.mul_le_mul_right u hL
  have b : (C:ℤ)*u ≤ B*(C+2)*u := by
    exact_mod_cast Nat.mul_le_mul_right u ((Nat.le_add_right C 2).trans
      (Nat.le_mul_of_pos_left _ hB))
  have h0 : 0 ≤ (C:ℤ)*u := by positivity
  have low : |∑ j with 2*e j ≤ -(L:ℤ)*u, (2:ℝ)^e j * (v j : ℝ)| ≤
      2 ^ (-(2*(B:ℤ)*(C+2)*u)) := by
    refine abs_sum_le_two_zpow (e:=-(3*(B:ℤ)*(C+2)*u)) (b:=C*u) ?_
      ((card_filter_le ..).trans (by simpa using hc)) ?_
    · intro i hi
      apply abs_mul_le_two (abs_two_zpow_le _) (b:=((C*u:ℕ):ℤ))
      · rw [zpow_natCast]; exact_mod_cast hv i
      push_cast
      linarith [(mem_filter.mp hi).2]
    push_cast
    linarith
  refine ⟨low.trans (zpow_le_zpow_right₀ (by norm_num) (by linarith)),?_⟩
  rw [← sum_filter_add_sum_filter_not univ (fun j => 2*e j ≤ -(L:ℤ)*u)] at he
  rw [← sub_eq_of_eq_add' he,zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0),mul_two]
  apply (abs_sub ..).trans
  apply add_le_add
  · rwa [← Int.natCast_mul,zpow_natCast]
  exact low.trans (zpow_le_zpow_right₀ (by norm_num) (by linarith))

end SumProductProof

end

