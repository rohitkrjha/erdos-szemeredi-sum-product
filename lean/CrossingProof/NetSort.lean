import CrossingProof.LayerSort
import CrossingProof.ThresholdSort
import CrossingProof.NetTrace

/- Chapter 8. §8.5. Realize bitonic sorting on the communication network. A trace ending with the input array certifies sorted order, including ties. -/
set_option autoImplicit false
set_option maxHeartbeats 1460000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

variable [LinearOrder α]

def sorter (b : ℕ) (α : Type) [LinearOrder α] : Net b α where
  depth := (layers b).length
  axis t := ((layers b).get t).axis
  upd t i := Bitonic.choose (smaller ((layers b).get t) i)
  run x t := ((layers b).take t.val).foldl advance x
  start _ := rfl
  step x t i := by
    simp only [Fin.val_succ,Fin.val_castSucc,List.take_succ_eq_append_getElem t.isLt,
      List.foldl_append]
    rfl

lemma sorter_output (x : Block b α) : (sorter b α).output x = Bitonic.sort b true x := by
  change ((layers b).take (layers b).length).foldl advance x = _
  rw [List.take_length,layers_sort]

lemma sorter_depth (b : ℕ) (α : Type) [LinearOrder α] : (sorter b α).depth ≤ b^2 :=
  length_layers

lemma sorter_monotone (x : Block b α) : Monotone ((sorter b α).output x) := by
  rw [sorter_output]
  exact Bitonic.monotone x

lemma sorter_sum {M : Type} [AddCommMonoid M] (x : Block b α) (f : α → M) :
    ∑ i, f ((sorter b α).output x i) = ∑ i, f (x i) := by
  rw [sorter_output]
  exact sort_value f true x

def CheckSorted (p : s.pid) (x : Block h α) (z : Dir s → (sorter (s.L+h) α).Trace) :=
  (sorter (s.L+h) α).Check p x z ∧ ∀ j, (sorter (s.L+h) α).last (z none) j = x j

lemma sorted_iff (x : s.pid → Block h α) (z : s.pid → (sorter (s.L+h) α).Trace) :
    (∀ p, CheckSorted p (x p) (star z p)) ↔
      z = (sorter (s.L+h) α).trace x ∧ Monotone (flatten s h x) := by
  unfold CheckSorted
  rw [forall_and,Net.check_iff]
  apply and_congr_right
  rintro rfl
  rw [← Bitonic.fixed]
  simp only [star,Function.comp_apply,look_none,Net.last_trace,sorter_output]
  constructor
  · intro e
    funext j
    obtain ⟨⟨p,k⟩,rfl⟩ := (slot s h).surjective j
    rw [e,flatten_slot]
  · intro e p i
    rw [e,flatten_slot]

end SumProductProof.Host

end

