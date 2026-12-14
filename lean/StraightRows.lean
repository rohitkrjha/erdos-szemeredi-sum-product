import HorizontalShifts

/- A limit with isometric rows throughout the upper half-plane. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

def Rows (p : Tariff XY) (L : ℝ) := ∀ x y t, 0 ≤ t → p.gap (x,t) (y,t) = |x-y| * L

open HalfPlane
theorem HalfPlane.flatten (h : HalfPlane p L V k) (hL : 0 ≤ L) :
    ∃ q, HalfPlane q L V k ∧ Rows q L := by
  obtain ⟨F,_,g,q,u⟩ := h.limited.select
  have e : Rows q L := by
    intro x y t ht
    rcases le_total x y with a|a
    · exact h.closes g u hL ht a
    · rw [q.gap_swap,abs_sub_comm]
      exact h.closes g u hL ht a
  refine ⟨q,⟨?_,fun x y t ht => (e x y t ht).le,fun x y => e x y 0 le_rfl,?_⟩,e⟩
  · intro x t s ht hs
    apply tendsto_nhds_unique_of_eventuallyEq (u.gap _ _) tendsto_const_nhds
    exact Eventually.of_forall fun r => by
      simp only [Tariff.pull_gap,shift,max_eq_left ht,max_eq_left hs,h.vertical _ t s ht hs]
  · intro x y t s ht hs
    apply ge_of_tendsto ((u.gap _ _).add_const _)
    exact Eventually.of_forall fun r => by
      simpa only [Tariff.pull_gap,shift,max_eq_left ht,max_eq_left hs,add_sub_add_left_eq_sub] using
        h.cross (r+x) (r+y) t s ht hs


end
end Ledger
