import CrossingProof.KeySupports

/- Chapter 8. §8.6. Reversing an internal dart negates its entire posting vector. The involution is a permutation even on fixed darts, so the internal sum is identically zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

open First
variable {V A K : Type} [Fintype V] {G : Map V} {u : Dart V → Socket A}

def dartCharge (u : Dart V → Socket A) (d : Dart V) := pairCharge (u d) (u d).swap

omit [Fintype V] in
lemma reverse_charge (h : G.Match u) (d : Dart V) : dartCharge u (G.flip d) = -dartCharge u d := by
  rw [dartCharge,h d,Prod.swap_swap]
  funext a
  simp only [dartCharge,pairCharge,postAt,Pi.add_apply,Pi.neg_apply]
  split_ifs <;> decide

lemma inner_zero (h : G.Match u) (k : V → K) (i : K) :
    (∑ d : Dart V, if k d.1 = i ∧ k (G.flip d).1 = i then dartCharge u d else 0) = 0 := by
  let f (d : Dart V) := if k d.1 = i ∧ k (G.flip d).1 = i then dartCharge u d else 0
  have s (d) : f (G.flip d) = -f d := by
    simp only [f,Map.flip_flip,reverse_charge h]
    by_cases a : k d.1 = i <;> by_cases b : k (G.flip d).1 = i <;> simp [a,b]
  have z : ∑ d, -f d = ∑ d, f d := Fintype.sum_equiv G.involutive.toPerm _ _ fun d => (s d).symm
  funext a
  rw [Finset.sum_neg_distrib] at z
  exact neg_eq_self.mp (congrFun z a)

end SumProductProof

end

