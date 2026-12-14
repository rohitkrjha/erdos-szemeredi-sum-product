import GapHomogeneity
import SeparatedAxes

/- The limiting price geometry gives a real norm without metric differentiation. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}
variable {a b z : XY}

namespace Balanced
variable (h : Balanced p L V k)
include h

lemma neg (a : XY) : p.gap (-a) 0 = p.gap a 0 := by
  rw [← h.translate (-a) 0 a,neg_add_cancel,zero_add,p.gap_swap]

lemma rescale (a : XY) (t : ℝ) : p.gap (t • a) 0 = |t| * p.gap a 0 := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht,h.positive _ ht]
  rw [abs_of_nonpos ht,← h.positive _ (neg_nonneg.mpr ht),neg_smul,h.neg]

def normOf (h : Balanced p L V k) (r : Rates L V k) : AddGroupNorm XY where
  toFun a := p.gap a 0
  map_zero' := p.gap_self _
  add_le' := h.triangular
  neg' := h.neg
  eq_zero_of_map_eq_zero' := h.definite r
end Balanced

theorem NonTree.balanced (h : NonTree) :
    ∃ (p : Tariff XY) (L V k : ℝ), Balanced p L V k ∧ Rates L V k := by
  obtain ⟨b⟩ := h.bend
  obtain ⟨d⟩ := b.fill
  obtain ⟨p,g⟩ := d.limit
  obtain ⟨q,u,e⟩ := g.flatten d.hpos.le
  obtain ⟨w,r⟩ := u.extend e
  obtain ⟨a,k⟩ := r.balance
  exact ⟨a,_,_,_,k,⟨d.short,d.nn,d.vpos⟩⟩


end
end Ledger
