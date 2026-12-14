import RootOperator

/- Chapter 7. Interpolate a specified tuple. Round each coefficient in the direction decreasing any prescribed linear expression in its errors. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

open Matrix

lemma coordinates (m : ℕ) (v : Row d) :
    ∃ c : Row d, ∀ i, ∑ j, basis m j i * c j = v i := by
  let w : Row d := fun i => v i / pt d i ^ m
  refine ⟨(V d)⁻¹.mulVec w, fun i => ?_⟩
  have e : (V d).mulVec ((V d)⁻¹.mulVec w) = w := by
    rw [mulVec_mulVec,mul_nonsing_inv _ (unitV d),one_mulVec]
  simp only [basis,mul_assoc,← Finset.mul_sum]
  change pt d i ^ m * ((V d).mulVec ((V d)⁻¹.mulVec w)) i = v i
  rw [e]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (nonzero _))

lemma signed_round (x a : ℝ) :
    ∃ z : ℤ, |(z:ℝ)-x| ≤ 1 ∧ a*((z:ℝ)-x) ≤ 0 := by
  rcases le_total 0 a with h|h
  · exact ⟨⌊x⌋,abs_le.mpr (by constructor <;> linarith [Int.floor_le x,Int.lt_floor_add_one x]),
      mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr (Int.floor_le _))⟩
  exact ⟨⌈x⌉,abs_le.mpr (by constructor <;> linarith [Int.le_ceil x,Int.ceil_lt_add_one x]),
    mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr (Int.le_ceil _))⟩

lemma directed {J : Type} [Fintype J] (σ : J → Fin (d+1)) (w : J → ℝ)
    (m : ℕ) (v : Row d) :
    ∃ c : Fin (d+1) → ℤ,
      (∀ i, |evalZ m c i - v i| ≤ ∑ j, |basis m j i|) ∧
      ∑ t, w t * (evalZ m c (σ t) - v (σ t)) ≤ 0 := by
  obtain ⟨b,hb⟩ := coordinates m v
  choose c he hs using fun j => signed_round (b j) (∑ t, w t * basis m j (σ t))
  have e (i) : evalZ m c i - v i = ∑ j, basis m j i * ((c j:ℝ) - b j) := by
    simp only [evalZ,mul_sub,Finset.sum_sub_distrib,hb]
  refine ⟨c,fun i => ?_,?_⟩
  · rw [e]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (he j)
  simp only [e,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  exact Finset.sum_nonpos (fun j _ => hs j)

end Ledger.Lift

end

