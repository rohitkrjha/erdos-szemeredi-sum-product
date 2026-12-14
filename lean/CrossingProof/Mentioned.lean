import CrossingProof.SummaryCode

/- Chapter 8. §8.7. Equality of two lists of signed postings needs tests only at the coordinates mentioned by at least one list. Missing coordinates and cancellations are covered without enumerating the alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Second

variable {C I J : Type} [Fintype I] [Fintype J]

def net (d : I → C) (a : I → ℤ) := ∑ i, postAt (d i) (a i)

lemma off (d : I → C) (a : I → ℤ) (c : C) (h : c ∉ Set.range d) : net d a c = 0 := by
  rw [net,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => h ⟨i,e.symm⟩

lemma compare_net (d : I → C) (a : I → ℤ) (e : J → C) (b : J → ℤ) :
    net d a = net e b ↔
    (∀ i, net d a (d i) = net e b (d i)) ∧ (∀ j, net d a (e j) = net e b (e j)) := by
  refine ⟨fun g => by rw [g]; simp,fun h => funext fun c => ?_⟩
  by_cases r : c ∈ Set.range d
  · obtain ⟨i,rfl⟩ := r
    exact h.1 i
  by_cases t : c ∈ Set.range e
  · obtain ⟨j,rfl⟩ := t
    exact h.2 j
  rw [off _ _ _ r,off _ _ _ t]

lemma net_bound (d : I → C) (a : I → ℤ) (c : C) {n : ℕ} (h : ∀ i, (a i).natAbs ≤ n) :
    (net d a c).natAbs ≤ Nat.card I * n := by
  rw [net,Finset.sum_apply]
  apply le_trans (Int.natAbs_sum_le ..)
  refine (Finset.sum_le_card_nsmul _ _ n ?_).trans ?_
  · intro i _
    unfold postAt
    split
    · exact h i
    · exact Nat.zero_le _
  rw [Finset.card_univ,Nat.card_eq_fintype_card,smul_eq_mul]

end SumProductProof.Second

end

