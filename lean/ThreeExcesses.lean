import AxisSlope

/- Translate the estimates on the integer grid to three lengths in
the normalized plane. A positive bend at length two will pay for
the two losses at lengths one and g. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def excess (u v : E) (h t : ℝ) := ‖h • u + t • v‖ + ‖h • u - t • v‖ - 2*h

lemma nonneg {u : E} (hu : ‖u‖ = 1) (v : E) (h t : ℝ) :
    0 ≤ excess u v h t := by
  have hv := norm_add_le (h • u + t • v) (h • u - t • v)
  rw [show h • u + t • v + (h • u - t • v) = (2*h) • u by module,
    norm_smul,hu,Real.norm_eq_abs,mul_one] at hv
  exact sub_nonneg.mpr ((le_abs_self _).trans hv)

lemma upper {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    excess u v 2 t ≤ 2*t := by
  have ha := norm_add_le ((2:ℝ) • u) (t • v)
  have hb := norm_sub_le ((2:ℝ) • u) (t • v)
  rw [norm_smul,norm_smul,Real.norm_ofNat,Real.norm_eq_abs,hu,hv,abs_of_nonneg ht] at ha hb
  unfold excess
  linarith only [ha,hb]

def aligned (A : Source) (r : ℝ) (k : ℤ) := (value A r k)⁻¹ • vec A r k

lemma normalized (A : Source) (r : ℝ) (k : ℤ) : ‖aligned A r k‖ = 1 := by
  have hp : 0 < value A r k := zero_lt_one.trans_le (away A r k)
  rw [aligned,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact inv_mul_cancel₀ hp.ne'

lemma normalized_gap (A : Source) (r : ℝ) (k n : ℤ) {h g : ℝ} (hh : 0 < h)
    (he : h*n = g) :
    excess (aligned A r k) A.axis h (g*r/value A r k) =
      h/value A r k * gap (value A r) n k := by
  let d := value A r k
  have hp : 0 < d := zero_lt_one.trans_le (away A r k)
  have e (j : ℤ) : h • aligned A r k + (h*j*r/d) • A.axis =
      (h/d) • vec A r (k+j) := by
    rw [plus,smul_add,aligned,smul_smul,smul_smul]
    change (h*d⁻¹) • vec A r k + _ = _
    rw [div_eq_mul_inv h d,show ((h*d⁻¹)*(j*r)) = h*j*r/d by ring]
  have e' : h • aligned A r k - (h*n*r/d) • A.axis =
      (h/d) • vec A r (k-n) := by
    rw [sub_eq_add_neg k, ← e, Int.cast_neg, mul_neg, neg_mul, neg_div, neg_smul,sub_eq_add_neg]
  rw [excess,← he,e,e',norm_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  change h/d * value A r (k+n) + h/d*value A r (k-n) - 2*h =
    h/d * (value A r (k+n)+value A r (k-n) - 2*d)
  field_simp

end
end Ledger.Bend
