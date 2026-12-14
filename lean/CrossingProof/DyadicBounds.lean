import CrossingProof.ModuloTwo

/- Chapter 8. §8.4. Elementary product and sum estimates for integer exponents. Positive exponents times integers can be removed exactly modulo two. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}

lemma prod_two_zpow (s : Finset I) (e : I → ℤ) : ∏ i ∈ s, (2:ℝ)^e i = 2^∑ i ∈ s, e i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih => rw [prod_insert h,sum_insert h,ih,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma abs_prod_le_two_zpow {s : Finset I} {f : I → ℝ} {e : I → ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2^e i) {m : ℤ} (a : ∑ i ∈ s, e i ≤ m) :
    |∏ i ∈ s, f i| ≤ 2^m := by
  rw [abs_prod]
  apply (prod_le_prod₀ (fun _ _ => abs_nonneg _) h).trans
  rw [prod_two_zpow]
  exact zpow_le_zpow_right₀ (by norm_num) a

lemma abs_sum_le_two_zpow {s : Finset I} {f : I → ℝ} {e : ℤ}
    (h : ∀ i ∈ s, |f i| ≤ 2^e) {b : ℕ} (hc : s.card ≤ 2^b) {m : ℤ} (a : b+e ≤ m) :
    |∑ i ∈ s, f i| ≤ 2^m := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum h).trans ?_)
  apply le_trans _ (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) a)
  rw [sum_const,nsmul_eq_mul,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma abs_mul_le_two {x y : ℝ} {a b c : ℤ} (h : |x| ≤ 2^a) (g : |y| ≤ 2^b)
    (u : a+b ≤ c) : |x*y| ≤ 2^c := by
  rw [abs_mul]
  refine (mul_le_mul h g (abs_nonneg _) (by positivity)).trans ?_
  rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) u
lemma abs_two_zpow_le (a : ℤ) : |(2:ℝ)^a| ≤ 2^a := (abs_of_pos (by positivity)).le

lemma Near.omit_pos {e : ℤ} (h : 0 < e) (a : ℤ) : Near 0 (2 ^ e * a) 0 := by
  let n := (e-1).toNat
  have eq : e = (n:ℤ)+1 := by dsimp [n]; omega
  refine ⟨2^n*a,?_⟩
  rw [sub_zero,abs_nonpos_iff,eq,zpow_add_one₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
  push_cast
  ring

lemma Near.omit_pos_sum (s : Finset I) (e v : I → ℤ) :
    Near 0 (∑ i ∈ s, 2 ^ e i * (v i : ℝ)) (∑ i ∈ s with e i ≤ 0, 2 ^ e i * (v i : ℝ)) := by
  rw [sum_filter]
  have h (i) (_ : i ∈ s) : Near 0 (2 ^ e i * (v i : ℝ))
      (if e i ≤ 0 then 2 ^ e i * (v i : ℝ) else 0) := by
    split
    · exact Near.refl _
    exact Near.omit_pos (by omega) _
  simpa only [sum_const_zero] using Near.sum h

end SumProductProof

end

