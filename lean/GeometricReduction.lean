import BoardIsometry
import OppositeTriangles
import SubmodularWidth

/- Reduction of the required source to the crossing and real approximation arguments. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}

theorem Least.calibrated (h : Least p) (u : Tested p.book) : Calibrated p.book where
  geom := h.metric.geometric
  test := u
  pair := h.metric
  mono a b := p.width_mono a b
  attach {D} {s} hs t := by
    rw [← h.metric]
    exact p.attach hs t
  triangle := h.opposite p.increment
  equal := p.book_equal

def RealTest := ∀ d : Stage, ∀ p : Tariff d.E, Least p → Tested p.book

theorem NonTree.source (h : NonTree) (u : RealTest) : Nonempty Source := by
  obtain ⟨d⟩ := h.plane
  have a : Isometric d.price := d.metric
  obtain ⟨p,k⟩ := a.minimize
  exact ⟨⟨d.E,d.offset,d.axis,d.unit,d.sep,p.book,k.calibrated (u d p k)⟩⟩


end
end Ledger
