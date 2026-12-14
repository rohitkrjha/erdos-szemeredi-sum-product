import CrossingProof.ProfileTotals

/- Chapter 8. §8.7. Expand the product of the signed panel counts by the finite product rule. A product with an empty choice type is zero, and an empty product is one. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

lemma price_sum {P : B.Panels} (e : B.correct P) :
    p.priced P = ∑ᶠ v : p.Choices, B.A.term (p.gather v) := by
  let J (i : p.Used) := B.Choice (p.key i) (p.item i)
  let T (i : p.Used) : Fintype (J i) := Fintype.ofFinite _
  let a (i : p.Used) (g : J i) := B.A.weights g.val
  have h (i : p.Used) : (P (p.len i)).value (p.bits i) = ∑ g, a i g := by
    rw [e (p.key i) (p.item i),count,finsum_eq_sum_of_fintype]
  rw [priced,Finset.prod_congr rfl (fun i _ => h i),Fintype.prod_sum a,
    Int.cast_sum,Finset.mul_sum,finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Soup.term,p.weights_eq,← p.shift_eq]

end SumProductProof.Second.Book.Profile

end

