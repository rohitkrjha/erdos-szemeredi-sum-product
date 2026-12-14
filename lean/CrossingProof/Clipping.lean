import CrossingProof.LowFactor
import CrossingProof.LowSets
import CrossingProof.DeepTerms
import CrossingProof.ClipRange

/- Chapter 8. §8.4. Clip a product of signed expansions in the required order. The small tail is estimated as a sum over low sets, with all high shifts still present. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof

open Finset
variable {I : Type}
variable [Fintype I] [DecidableEq I] {J : I → Type} [∀ i, Fintype (J i)]

theorem clip_prod (B C L u N : ℕ) (d : ℤ) (e v : (i : I) → J i → ℤ) (x : I → ℝ)
    (hB : 0 < B) (hu : 0 < u) (hL : 8*B*(C+2) ≤ L)
    (hd : d ≤ 0) (hI : Fintype.card I ≤ N)
    (hJ : ∀ i, Fintype.card (J i) ≤ 2^(C*u))
    (hx : ∀ i, |x i| ≤ 2^(C*u))
    (hv : ∀ i j, |v i j| ≤ 2^(C*u))
    (he : ∀ i, x i = ∑ j, 2 ^ e i j * (v i j : ℝ)) :
    Near (err (C*u*N)) (2 ^ d * ∏ i, x i)
      (∑ j : ∀ i, J i with Clip B L u N d (fun i => e i (j i)),
        2 ^ (d + ∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)) := by
  by_cases depth : -(L:ℤ)*u*N ≤ d
  swap
  · simp only [Clip,depth,false_and,filter_false,sum_empty]
    exact too_deep x hI hx ((Nat.mul_le_mul (by omega) (by omega)).trans hL) depth
  let low (i) (j : J i) := 2*e i j ≤ -(L:ℤ)*u
  let good (j : ∀ i, J i) := B * (lowSet low j).card ≤ N
  let f (i) (j : J i) : ℝ := 2^e i j * (v i j : ℝ)
  let t (j : ∀ i, J i) : ℝ := 2^(d+∑ i, e i (j i)) * ((∏ i, v i (j i) : ℤ) : ℝ)
  have eval (j) : t j = 2^d * ∏ i, f i (j i) := by
    simp only [t,f,prod_mul_distrib,prod_two_zpow,Int.cast_prod,
      zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),mul_assoc]
  have full : 2^d * ∏ i, x i = ∑ j, t j := by
    simp_rw [eval,← mul_sum,he,Fintype.prod_sum]
    rfl
  have factors (i) := factor_bounds B C L u hB hL _ _ _ (hx i) (hv i) (hJ i) (he i)
  have tail : |∑ j with ¬good j, ∏ i, f i (j i)| ≤ 2^(-((C*u*N:ℕ):ℤ)) :=
    tail_bound f low (fun S => ¬B*S.card ≤ N) _ _ _
      (fun i => (factors i).1) (fun i => (factors i).2) (low_set_cost hI hu)
  have a : Near (err (C*u*N)) (2^d * ∏ i, x i) (∑ j with good j, t j) := by
    apply Near.of_abs
    rw [full,← sum_filter_add_sum_filter_not univ good,add_sub_cancel_left,err_eq_zpow]
    simp_rw [eval,← mul_sum]
    exact abs_mul_le_two (abs_two_zpow_le _) tail (add_le_of_nonpos_left hd)
  have b := Near.omit_pos_sum (univ.filter good) (fun j => d+∑ i, e i (j i)) (fun j => ∏ i, v i (j i))
  rw [filter_filter] at b
  simpa only [Clip,depth,true_and,add_zero,good,lowSet,low,t] using a.trans b

end SumProductProof

end

