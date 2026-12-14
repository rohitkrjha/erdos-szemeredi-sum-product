import ZoomSeparation

/- A half-plane carrying all prices in the limit of rescalings. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
abbrev XY := ℝ × ℝ

structure HalfPlane (p : Tariff XY) (L V k : ℝ) : Prop where
  vertical (x t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    p.gap (x,t) (x,s) = |t-s| *V
  horizontal (x y t : ℝ) (ht : 0 ≤ t) :
    p.gap (x,t) (y,t) ≤ |x-y| *L
  base (x y : ℝ) :
    p.gap (x,0) (y,0) = |x-y| *L
  cross (x y t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    |t-s| *V ≤ p.gap (x,t) (y,s) + k*|x-y|

theorem Fan.limit (d : Fan) :
    ∃ p, HalfPlane p d.horizontal d.speed d.k := by
  obtain ⟨G,_,g,p,h⟩ := d.limited.select
  have m (x : ℝ) := (d.speed_limit x).mono_left g
  refine ⟨p,?_⟩
  constructor
  · intro x t s ht hs
    exact tendsto_nhds_unique_of_eventuallyEq (h.gap _ _) ((m x).const_mul _) ((d.rise _ _ _ ht hs).filter_mono g)
  · intro x y t ht
    exact le_of_tendsto (h.gap _ _) ((d.across _ _ _ ht).filter_mono g)
  · intro x y
    exact tendsto_nhds_unique_of_eventuallyEq (h.gap _ _) tendsto_const_nhds ((d.ground x y).filter_mono g)
  · intro x y t s ht hs
    have a := le_of_tendsto_of_tendsto
      (((m x).const_mul t).sub ((m y).const_mul s)).abs
      ((h.gap (x,t) (y,s)).add_const (d.k*|x-y|))
      ((d.transverse _ _ _ _ ht hs).filter_mono g)
    rwa [← sub_mul,abs_mul,abs_of_pos d.vpos] at a


end
end Ledger
