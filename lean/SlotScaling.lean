import SignedWeights

/- Homogeneity from a torus action over an infinite field. -/
set_option autoImplicit false
set_option maxHeartbeats 610000

namespace SlotScaling
noncomputable section
open Classical Finset MvPolynomial SignedWeights
open Finsupp (weight)

variable {α β K : Type} [Field K] {w : α → ℕ}
variable {f : MvPolynomial α K} {d : ℕ}

def dilate (w : α → ℕ) (t : K) : MvPolynomial α K →+* MvPolynomial α K :=
  (aeval (fun i => C (t ^ w i) * X i)).toRingHom

lemma dilate_X (w : α → ℕ) (t : K) (i : α) :
    dilate w t (X i) = C (t ^ w i) * X i := aeval_X _ _

lemma dilate_monomial (w : α → ℕ) (t : K) (x : α →₀ ℕ) (a : K) :
    dilate w t (monomial x a) = C (t ^ weight w x) * monomial x a := by
  rw [monomial_eq]
  change aeval (fun i => C (t ^ w i) * X i) _ = _
  simp only [map_mul,aeval_C,algebraMap_eq,Finsupp.prod,map_prod,map_pow,aeval_X,
    mul_pow,prod_mul_distrib]
  have he : ∏ i ∈ x.support, ((C t : MvPolynomial α K) ^ w i) ^ x i =
      C t ^ weight w x := by
    simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,Finsupp.weight_apply,Finsupp.sum,
      smul_eq_mul,mul_comm]
  rw [he]
  ring

lemma dilate_coeff (t : K) {x : α →₀ ℕ} (hx : x ∈ f.support) :
    (dilate w t f).coeff x = t ^ weight w x * f.coeff x := by
  conv_lhs => rw [← support_sum_monomial_coeff f,map_sum]
  rw [coeff_sum,sum_eq_single x]
  · rw [dilate_monomial,coeff_C_mul,coeff_monomial,ite_eq_left rfl]
  · intro i _ hi
    rw [dilate_monomial,coeff_C_mul,coeff_monomial,ite_eq_right hi,mul_zero]
  · exact fun h => False.elim (h hx)

variable [Infinite K]

lemma weights_eq (h : ∀ t, dilate w t f = C (t^d)*f)
    {x : α →₀ ℕ} (hx : x ∈ f.support) : weight w x = d := by
  have he (t : K) := dilate_coeff (w := w) t hx
  have hp : (Polynomial.X : Polynomial K) ^ weight w x = Polynomial.X ^ d := by
    apply Polynomial.funext
    intro t
    have ht := he t
    rw [h,coeff_C_mul] at ht
    simpa using (mul_right_cancel₀ (mem_support_iff.mp hx) ht.symm)
  simpa using congrArg Polynomial.natDegree hp

lemma dilated_bound (h : ∀ t, dilate w t f = C (t^d)*f) {v : α → ℤ} {a : ℤ}
    (h1 : ∀ i, w i ≤ d → v i ≤ a * w i) : Bound v (a*d) f := by
  intro x hx
  have he := weights_eq h hx
  rw [← he,← stat_nat,← stat_mul]
  rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum,Finsupp.sum]
  apply sum_le_sum
  intro i hi
  simp only [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact h1 i ((Finsupp.le_weight_of_ne_zero' w (Finsupp.mem_support_iff.mp hi)).trans_eq he)
end
end SlotScaling
