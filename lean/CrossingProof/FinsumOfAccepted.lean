import CrossingProof.SignedTotals

/- Chapter 8. §8.6. Changing variables along a bijection defined only on the accepted indices. The codomain is finite by a cardinality bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

lemma accepted_sum {I J : Type} [Fintype I] (fin : Finite J)
    (p : I → Prop) [DecidablePred p] (e : Subtype p → J)
    (f : I → ℝ) (g : J → ℝ) (bij : Function.Bijective e)
    (eq : ∀ i, g (e i) = f i.val) :
    ∑ᶠ j, g j = ∑ i, if p i then f i else 0 := by
  let _ := Fintype.ofFinite J
  rw [finsum_eq_sum_of_fintype,← Finset.sum_filter,Finset.sum_subtype (p:=p) _ (by simp)]
  exact (Fintype.sum_bijective e bij _ _ fun i => (eq i).symm).symm

end SumProductProof.First

end

