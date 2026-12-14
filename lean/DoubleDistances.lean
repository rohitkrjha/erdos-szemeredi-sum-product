import PointwiseMinimum

/- Rescaling at double distance preserves both sets of coordinate lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Flat
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

lemma family (L V k : ℝ) : ClosedFamily (fun q => Flat q L V k) := by
  constructor
  · rintro ⟨x,t⟩ ⟨y,s⟩
    exact ⟨_,fun p hp => hp.upper x y t s⟩
  intro ι F _ q p h e
  constructor
  · intro x t s
    apply tendsto_nhds_unique_of_eventuallyEq (h.gap _ _) tendsto_const_nhds
    exact Eventually.of_forall fun i => (e i).vertical x t s
  · intro x y t
    apply tendsto_nhds_unique_of_eventuallyEq (h.gap _ _) tendsto_const_nhds
    exact Eventually.of_forall fun i => (e i).horizontal x y t
  · intro x y t s
    apply ge_of_tendsto ((h.gap _ _).add_const _)
    exact Eventually.of_forall fun i => (e i).cross x y t s

def twice (p : Tariff XY) : Tariff XY :=
  (p.pull (fun x => x+x)).scale (1/2) (by norm_num)

lemma twice_at (x y : XY) : (twice p).gap x y = p.gap (x+x) (y+y) / 2 := by
  rw [twice,Tariff.scale_gap,Tariff.pull_gap]
  ring

lemma two_diff (x y : ℝ) : |x+x-(y+y)| = 2 * |x-y| := by
  rw [show x+x-(y+y) = 2*(x-y) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

lemma doubled (h : Flat p L V k) : Flat (twice p) L V k := by
  constructor
  · intro x t s
    rw [twice_at]
    change p.gap (x+x,t+t) (x+x,s+s) / 2 = _
    rw [h.vertical,two_diff]
    ring
  · intro x y t
    rw [twice_at]
    change p.gap (x+x,t+t) (y+y,t+t) / 2 = _
    rw [h.horizontal,two_diff]
    ring
  · intro x y t s
    rw [twice_at]
    change _ ≤ p.gap (x+x,t+t) (y+y,s+s) / 2 + _
    have a := h.cross (x+x) (y+y) (t+t) (s+s)
    rw [two_diff,two_diff] at a
    linarith only [a]

lemma shorter (h : Flat p L V k) (x y : XY) :
    (twice p).gap x y ≤ p.gap x y := by
  have a := p.gap_triangle (x+x) (y+x) (y+y)
  rw [h.translate,add_comm y x,h.translate] at a
  rw [twice_at]
  linarith only [a]


end
end Ledger.Flat
