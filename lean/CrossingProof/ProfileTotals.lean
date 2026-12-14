import CrossingProof.ProfileGroups

/- Chapter 8. §8.7. The profile constraints are exactly the original global constraints plus the sparse-volume test. The identity includes the empty profile and arbitrary multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

variable (v : p.Choices)

lemma volume_eq : p.volume = B.A.sparsity (p.gather v) := by
  let := Fintype.ofFinite B.A.Key
  rw [volume,Soup.sparsity,finsum_eq_sum_of_fintype]
  apply Fintype.sum_of_injective p.key p.distinct
  · intro k e
    simp [p.missing v k e,Soup.charges]
  intro i
  rw [p.recover,ite_eq_right (v i).property.1,B.reported_length (v i).property.2.2]

lemma mass_eq : p.mass = (p.gather v).card := by
  rw [mass,gather,Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => (v i).property.2.2.2.1

lemma shift_eq : p.shift = B.A.exponent (p.gather v) := by
  rw [shift,Soup.exponent,gather,First.Library.map_pile,Multiset.sum_sum]
  exact Finset.sum_congr rfl fun i _ => (v i).property.2.2.2.2.1

lemma totals_eq : p.totals = B.A.charges (p.gather v) := by
  rw [totals,Soup.charges,gather,First.Library.map_pile,Multiset.sum_sum]
  exact Finset.sum_congr rfl fun i _ => (v i).property.2.2.2.2.2

lemma weights_eq :
    B.A.weights (p.gather v) = ∏ i, B.A.weights (v i).val := by
  rw [Soup.weights,gather,First.Library.map_pile,Multiset.prod_sum]
  rfl

lemma allowed_iff (x : s.Input) : p.Allowed x ↔ B.A.Valid x (p.gather v) := by
  constructor
  · rintro ⟨_,e,l,h,a⟩
    rw [p.mass_eq v] at e
    rw [p.shift_eq v] at l h
    rw [p.totals_eq v] at a
    exact ⟨e,l,h,a⟩
  intro g
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [p.volume_eq v]
    exact B.small.sparse x _ g
  · rw [p.mass_eq v]; exact g.size
  · rw [p.shift_eq v]; exact g.lo
  · rw [p.shift_eq v]; exact g.hi
  rw [p.totals_eq v]; exact g.charges

end SumProductProof.Second.Book.Profile

end

