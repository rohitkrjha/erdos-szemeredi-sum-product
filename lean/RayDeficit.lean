import HalfPlaneLimit

/- The total horizontal distance lost along a whole ray is uniformly bounded. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.HalfPlane
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

variable (h : HalfPlane p L V k)
include h

lemma manhattan (x y t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    p.gap (x,t) (y,s) ≤ |x-y| *L + |t-s| *V := by
  apply (p.gap_triangle _ (y,t) _).trans
  exact add_le_add (h.horizontal x y t ht) (h.vertical y t s ht hs).le

def deficit (p : Tariff XY) (L t x : ℝ) := x*L - p.gap (0,t) (x,t)

omit h in
lemma price (x y : ℝ) :
    (y-x)*L - p.gap (x,t) (y,t) ≤ deficit p L t y - deficit p L t x := by
  unfold deficit
  linarith only [p.gap_triangle (0,t) (x,t) (y,t)]

lemma increasing (ht : 0 ≤ t) : Monotone (deficit p L t) := by
  intro x y xy
  have a := h.horizontal x y t ht
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr xy)] at a
  exact sub_nonneg.mp ((sub_nonneg.mpr a).trans (price (L := L) (p := p) (t := t) x y))

lemma bounded (hL : 0 ≤ L) (ht : 0 ≤ t) :
    BddAbove (Set.range (deficit p L t)) := by
  refine ⟨2*(t*V),?_⟩
  rintro _ ⟨x,rfl⟩
  have a := p.gap_diff (0,0) (x,0) (0,t) (x,t)
  rw [h.base,h.vertical 0 0 t le_rfl ht,h.vertical x 0 t le_rfl ht,zero_sub,zero_sub,
    abs_neg,abs_neg,abs_of_nonneg ht] at a
  unfold deficit
  linarith only [(abs_le.mp a).2,mul_le_mul_of_nonneg_right (le_abs_self x) hL]


end
end Ledger.HalfPlane
