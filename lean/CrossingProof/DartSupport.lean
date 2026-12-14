import CrossingProof.CrossingCharges

/- Chapter 8. §8.6. The total size of the port supports over all groups is at most twice the number of crossing darts. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

open First
variable {V A K X : Type} [Finite V] [Fintype K] [Finite A]

lemma total_ports (G : Map V) (F : X → Port → Socket A) (k : X → K) (f : V → X)
    (m : G.Match (onPorts F f)) :
    (∑ i, supportSize (((Multiset.tab f).filter (fun x => k x = i)).map (portCharge F)).sum) ≤
      G.cross (k ∘ f) * 2 := by
  let := Fintype.ofFinite V
  let q := k ∘ f
  let edge (d : Dart V) := q d.1 ≠ q (G.flip d).1
  let C := dartCharge (onPorts F f)
  have cost (i) : supportSize
      (((Multiset.tab f).filter (fun x => k x = i)).map (portCharge F)).sum ≤
      ∑ d : Dart V, (if q d.1 = i ∧ edge d then 2 else 0) := by
    rw [group_ports F k f m]
    refine (supportSize_sum _ _).trans ?_
    apply Finset.sum_le_sum
    intro d _
    change supportSize (if q d.1 = i ∧ edge d then C d else 0) ≤ _
    split
    · exact supportSize_pair _ _
    simp
  refine (Finset.sum_le_sum fun i _ => cost i).trans ?_
  rw [Finset.sum_comm]
  have one (d : Dart V) :
      (∑ i, if q d.1 = i ∧ edge d then (2:ℕ) else 0) = if edge d then 2 else 0 := by
    by_cases e : edge d <;> simp [e]
  simp_rw [one]
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,Map.cross,Nat.card_eq_fintype_card,
    Fintype.card_subtype]

end SumProductProof

end

