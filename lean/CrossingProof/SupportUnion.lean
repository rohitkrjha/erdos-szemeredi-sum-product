import CrossingProof.KeyMass
import CrossingProof.OppositeUnits

/- Chapter 8. §8.6. A finite sum cannot have nonzero coordinates outside the union of the summands' supports. Opposite unit postings cost at most two coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable {A I : Type} [Finite A]

lemma supportSize_add (u v : A → ℤ) :
    supportSize (u+v) ≤ supportSize u + supportSize v := by
  let := Fintype.ofFinite A
  rw [supportSize_eq,supportSize_eq,supportSize_eq,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.add_apply]
  split_ifs <;> omega

lemma supportSize_sum (s : Finset I) (u : I → A → ℤ) :
    supportSize (∑ i ∈ s, u i) ≤ ∑ i ∈ s, supportSize (u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (supportSize_add _ _).trans (Nat.add_le_add_left ih _)

lemma supportSize_unit (a : A) (z : ℤ) : supportSize (postAt a z) ≤ 1 := by
  let := Fintype.ofFinite A
  rw [supportSize_eq,Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · split <;> decide
  intro b _ h
  simp [postAt,h]

lemma supportSize_pair (a b : A) : supportSize (First.pairCharge a b) ≤ 2 :=
  (supportSize_add _ _).trans (Nat.add_le_add (supportSize_unit a 1) (supportSize_unit b (-1)))

end SumProductProof

end

