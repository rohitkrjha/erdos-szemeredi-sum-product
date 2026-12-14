import CrossingProof.AreaBands
import CrossingProof.OrderedPins

/- Chapter 8. §8.6. At the header the flow is zero. Decompose the remaining terminal sequence exactly in the consecutive order of the socket indices. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

open Map
variable {s : Scale}

lemma grouped (u : Fin s.ports → Plane) (head : ∀ k, u (s.slotH k) = 0)
    (band : ∀ a, ∑ j, (u (s.socket a j)).1 = 0) :
    lineArea u = ∑ a, lineArea (fun j => u (s.socket a j)) := by
  have z (h : s.headLen ≤ s.headLen + s.L*s.n) :
      (fun k => u (Fin.castLE h k)) = fun _ => 0 := funext head
  have ind (a : Fin s.L) (j : Fin s.n) (h : a.val*s.n+j.val < s.L*s.n) :
      (⟨_,h⟩ : Fin (s.L*s.n)) = finProdFinEquiv (a,j) :=
    Fin.ext (by simp [Nat.add_comm,Nat.mul_comm])
  unfold lineArea
  rw [List.ofFn_add,List.ofFn_mul]
  simp only [z,List.ofFn_const,ind,area_append,units_zero,List.sum_replicate,smul_zero,
    zero_add]
  have left (p : Plane) : wedge 0 p = 0 := by simp [wedge]
  rw [left,add_zero,(vertical_append _ ?_).2,List.map_ofFn,List.sum_ofFn]
  · rfl
  intro b hb
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hb
  rw [List.sum_ofFn,Prod.fst_sum]
  exact band a

end SumProductProof.First

end

