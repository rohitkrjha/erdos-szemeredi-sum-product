import StraightRows

/- Lift by vertical translations to the full plane. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

structure Flat (p : Tariff XY) (L V k : ℝ) : Prop where
  vertical (x t s : ℝ) : p.gap (x,t) (x,s) = |t-s| * V
  horizontal (x y t : ℝ) : p.gap (x,t) (y,t) = |x-y| * L
  cross (x y t s : ℝ) : |t-s| * V ≤ p.gap (x,t) (y,s) + k*|x-y|

namespace HalfPlane
def lift (r : ℝ) (z : XY) : XY := (z.1,r+z.2)

lemma high (t : ℝ) : ∀ᶠ r in atTop, 0 ≤ r+t := (goes t).eventually (eventually_ge_atTop 0)

theorem extend (h : HalfPlane p L V k) (e : Rows p L) : ∃ q, Flat q L V k := by
  have b : Limited (fun r => p.pull (lift r)) atTop := by
    rintro ⟨x,t⟩ ⟨y,s⟩
    refine ⟨|x-y| * L + |t-s| * V,?_⟩
    filter_upwards [high t,high s] with r a b
    simpa only [Tariff.pull_gap,lift,add_sub_add_left_eq_sub] using
      h.manhattan x y (r+t) (r+s) a b
  obtain ⟨F,_,g,q,u⟩ := b.select
  have h' (t) := (high t).filter_mono g
  refine ⟨q,?_⟩
  constructor
  · intro x t s
    apply tendsto_nhds_unique_of_eventuallyEq (u.gap _ _) tendsto_const_nhds
    filter_upwards [h' t,h' s] with r a b
    simpa only [Tariff.pull_gap,lift,add_sub_add_left_eq_sub] using h.vertical x _ _ a b
  · intro x y t
    apply tendsto_nhds_unique_of_eventuallyEq (u.gap _ _) tendsto_const_nhds
    filter_upwards [h' t] with r a
    simpa only [Tariff.pull_gap,lift] using e x y _ a
  · intro x y t s
    apply ge_of_tendsto ((u.gap _ _).add_const _)
    filter_upwards [h' t,h' s] with r a b
    simpa only [Tariff.pull_gap,lift,add_sub_add_left_eq_sub] using h.cross x y _ _ a b
end HalfPlane


end
end Ledger
