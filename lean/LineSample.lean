import ThreeExcesses
import DyadicBend

/- The height of the two displaced vertices can be made arbitrarily
small after fixing the long side. No differentiability assumptions on
the norm are needed. -/
set_option autoImplicit false
set_option maxHeartbeats 990000
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Sample (u v : E) (g t b : ℝ) : Prop where
  unit : ‖u‖ = 1
  axis : ‖v‖ = 1
  positive : 0 < b
  limit : b ≤ 10*t
  low : excess u v 1 t ≤ b
  far : excess u v g t ≤ b/g
  saving : b ≤ 5*excess u v 2 t

lemma sample (A : Source) (j : ℕ) {g z : ℝ} (hg : g = 2*2^j) (hz : 0 < z) :
    ∃ u v : A.E, ∃ t b : ℝ, 0 < t ∧ t ≤ z ∧ Sample u v g t b := by
  have hp : 0 < g := hg.symm ▸ (by positivity : (0:ℝ)<2*2^j)
  let r := z/g
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨k,hk⟩ := suitable (slope_bound A hr) (gap_nonneg A r) (gap_positive A hr) j
  let d := value A r k
  let t := g*r/d
  let u := aligned A r k
  let b := 5*excess u A.axis 2 t
  have hd : 1 ≤ d := away A r k
  have hd' := zero_lt_one.trans_le hd
  have ht : 0 < t := by unfold t; positivity
  have hu : ‖u‖ = 1 := normalized A r k
  have h1 : excess u A.axis 1 t = 1/d * gap (value A r) (2*2^j) k :=
    normalized_gap _ _ _ _ one_pos (by push_cast;rw [one_mul,hg])
  have h2 : excess u A.axis 2 t = 2/d * gap (value A r) (2^j) k :=
    normalized_gap _ _ _ _ (by norm_num) (by push_cast;exact hg.symm)
  have h3 : excess u A.axis g t = g/d * gap (value A r) 1 k :=
    normalized_gap _ _ _ _ hp (by simp)
  have hb : excess u A.axis 1 t + g * excess u A.axis g t < b := by
    unfold b
    rw [h1,h2,h3]
    field_simp
    rw [hg]
    linarith only [hk]
  have hs := nonneg hu A.axis 1 t
  have hx := mul_nonneg hp.le (nonneg hu A.axis g t)
  refine ⟨u,A.axis,t,b,ht,?_,hu,A.unit,lt_of_le_of_lt (add_nonneg hs hx) hb,?_,
    by linarith only [hb,hx],?_,le_rfl⟩
  · have eq : g*r = z := mul_div_cancel₀ z hp.ne'
    rw [show t = g*r/d from rfl,eq]
    exact div_le_self hz.le hd
  · unfold b
    linarith only [upper hu A.unit ht.le]
  rw [le_div_iff₀ hp]
  linarith only [hb,hs]

end
end Ledger.Bend
