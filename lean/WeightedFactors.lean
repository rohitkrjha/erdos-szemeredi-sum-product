import SignedWeights

/- A nonzero multiple of a polynomial has at least its weighted degree.
The proof keeps the top weight part and works with zero weights. -/
set_option autoImplicit false
set_option maxHeartbeats 470000
namespace WeightedFactors
noncomputable section
open Classical Finset MvPolynomial SignedWeights
open Finsupp (weight)

variable {α R : Type} [CommRing R] {w v : α → ℤ} {d : ℤ} {f g : MvPolynomial α R}

def opposite (w : α → ℤ) := fun i => -1 * w i

lemma op_weight (x : α →₀ ℕ) : weight (opposite w) x = -weight w x := by
  exact (stat_mul w x (-1)).trans (neg_one_mul _)

lemma separate (hf : f ≠ 0) (w : α → ℤ) :
    ∃ a : ℤ, ∃ x ∈ f.support, weight w x = a ∧ Bound w a f ∧
    ∃ P : MvPolynomial α R, P ≠ 0 ∧ Bound w a P ∧
      Bound (opposite w) (-a) P ∧ Bound w (a-1) (f-P) := by
  obtain ⟨x,hx,h⟩ := Finset.exists_max_image f.support (weight w) (support_nonempty.mpr hf)
  let s := f.support.filter (fun y => weight w y = weight w x)
  let P := ∑ y ∈ s, monomial y (f.coeff y)
  refine ⟨_,x,hx,rfl,h,P,?_,?_,?_,?_⟩
  · have hc : P.coeff x = f.coeff x := by
      rw [show P = ∑ y ∈ s, monomial y (f.coeff y) from rfl,coeff_sum,sum_eq_single_of_mem x
        (show x ∈ s from mem_filter.mpr ⟨hx,rfl⟩),coeff_monomial,ite_eq_left rfl]
      exact fun y _ hy => by rw [coeff_monomial,ite_eq_right hy]
    intro h0
    apply mem_support_iff.mp hx
    rw [← hc,h0]
    simp
  · refine Bound.sum fun y hy => (atom _ _ _).mono ?_
    exact (mem_filter.mp hy).2.le
  · refine Bound.sum fun y hy => (atom _ _ _).mono ?_
    rw [op_weight,(mem_filter.mp hy).2]
  have he : P + ∑ y ∈ f.support with ¬weight w y = weight w x, monomial y (f.coeff y) = f :=
    (sum_filter_add_sum_filter_not ..).trans (support_sum_monomial_coeff f)
  rw [sub_eq_iff_eq_add'.mpr he.symm]
  refine Bound.sum fun y hy => (atom _ _ _).mono ?_
  obtain ⟨hy,hn⟩ := mem_filter.mp hy
  have := h y hy
  omega

variable [IsDomain R]
lemma factor (hw : ∀ i, 0 ≤ w i) (hf : f ≠ 0) (h : Bound w d (f*g)) : Bound w d g := by
  by_cases hg : g = 0
  · rw [hg]
    exact Bound.zero _ _
  obtain ⟨a,x,hx,he,hf',P,hP,hp,hp',hr⟩ := separate hf w
  obtain ⟨b,_,_,_,hg',Q,hQ,_,hq',hs⟩ := separate hg w
  have ha : 0 ≤ a := by
    rw [← he,Finsupp.weight_apply,Finsupp.sum]
    exact sum_nonneg fun i _ => nsmul_nonneg (hw i) _
  apply hg'.mono
  by_contra! hh
  have hb : Bound w (a+b-1) (P*Q) := by
    rw [show P*Q = f*g - (f-P)*g - P*(g-Q) by ring]
    exact ((h.mono (by omega)).sub ((hr.mul hg').mono (by omega))).sub
      ((hp.mul hs).mono (by omega))
  obtain ⟨y,hy⟩ := support_nonempty.mpr (mul_ne_zero hP hQ)
  have h1 := hb _ hy
  have h2 := (hp'.mul hq') _ hy
  rw [op_weight] at h2
  omega
end
end WeightedFactors
