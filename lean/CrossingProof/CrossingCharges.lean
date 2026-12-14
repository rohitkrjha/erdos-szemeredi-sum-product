import CrossingProof.InsideCancel

/- Chapter 8. §8.6. After internal cancellation only darts leaving the key can contribute. Each such dart is charged to its starting vertex exactly once. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

open First
variable {V A K X : Type} [Fintype V] {G : Map V} {u : Dart V → Socket A}

lemma outward (h : G.Match u) (k : V → K) (i : K) :
    (∑ d : Dart V, if k d.1 = i then dartCharge u d else 0) =
     ∑ d : Dart V, if k d.1 = i ∧ k d.1 ≠ k (G.flip d).1 then dartCharge u d else 0 := by
  conv_rhs => rw [← zero_add (∑ d : Dart V, if k d.1 = i ∧ k d.1 ≠ k (G.flip d).1 then dartCharge u d else 0)]
  conv_rhs => lhs; rw [← inner_zero h k i]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  by_cases e : k d.1 = i
  · by_cases r : k (G.flip d).1 = i
    · simp [e,r]
    simp [e,r,Ne.symm r]
  simp [e]

lemma group_ports (F : X → Port → Socket A) (k : X → K) (f : V → X)
    (m : G.Match (onPorts F f)) (i : K) :
    (((Multiset.tab f).filter (fun x => k x = i)).map (portCharge F)).sum =
      ∑ d : Dart V, if k (f d.1) = i ∧ k (f d.1) ≠ k (f (G.flip d).1) then
        dartCharge (onPorts F f) d else 0 := by
  rw [sum_selected]
  refine Eq.trans ?_ (outward m (k ∘ f) i)
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  by_cases e : k (f v) = i
  · simp only [e,Function.comp_apply,↓reduceIte]
    rfl
  simp [e]

end SumProductProof

end

