import CrossingProof.DyadicBounds

/- Chapter 8. §8.4. When the previous exponent is too negative, the full term is negligible. Also record the exponent accounting for the union over all subsets of low parts. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}

variable [Fintype I] {C L u N : ℕ} {d : ℤ}

lemma too_deep (x : I → ℝ) (h : Fintype.card I ≤ N) (size : ∀ i, |x i| ≤ 2^(C*u))
    (a : 2*C ≤ L) (deep : ¬ -(L:ℤ)*u*N ≤ d) :
    Near (err (C*u*N)) (2^d * ∏ i, x i) 0 := by
  apply Near.of_abs
  rw [sub_zero,err_eq_zpow]
  apply abs_mul_le_two (abs_two_zpow_le d) (b:=((C*u*N:ℕ):ℤ))
  · apply abs_prod_le_two_zpow (e:=fun _ => ((C*u:ℕ):ℤ))
    · intro i _
      rw [zpow_natCast]
      exact size i
    rw [sum_const,nsmul_eq_mul,card_univ,mul_comm]
    exact_mod_cast Nat.mul_le_mul_left _ h
  have hL : 2*(C:ℤ)*u*N ≤ L*u*N := by
    exact_mod_cast Nat.mul_le_mul_right N (Nat.mul_le_mul_right u a)
  push_cast
  linarith

lemma low_set_cost {B : ℕ} (h : Fintype.card I ≤ N) (hu : 0 < u)
    (S : Finset I) (e : ¬ B*S.card ≤ N) :
    (Fintype.card I:ℤ)*((C:ℤ)*u+1+1) - S.card*(2*(B:ℤ)*(C+2)*u) ≤ -((C*u*N:ℕ):ℤ) := by
  have a : (N:ℤ) ≤ B*S.card := by exact_mod_cast (lt_of_not_ge e).le
  have i : (Fintype.card I:ℤ) ≤ N := by exact_mod_cast h
  have h1 := mul_le_mul_of_nonneg_right a (show 0 ≤ ((C:ℤ)+2)*u by positivity)
  have h2 := mul_le_mul_of_nonneg_right i (show 0 ≤ (C:ℤ)*u+1+1 by positivity)
  have h3 := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ u by omega) (show (0:ℤ) ≤ N by positivity)
  push_cast
  linarith

end SumProductProof

end

