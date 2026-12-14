import DifferenceMass
import PlaneSource

/- The norm along a line separated from the origin has nonzero
second-difference mass, including in nonsmooth norms. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable (A : Source) (r : ℝ)

def vec (k : ℤ) := A.offset + ((k:ℝ)*r) • A.axis
def value (k : ℤ) := ‖vec A r k‖

lemma away (k : ℤ) : 1 ≤ value A r k := A.sep _

lemma plus (k n : ℤ) : vec A r (k+n) = vec A r k + ((n:ℝ)*r) • A.axis := by
  rw [vec,vec,Int.cast_add,add_mul,add_smul,add_assoc]

lemma gap_nonneg (n k : ℤ) : 0 ≤ gap (value A r) n k := by
  have he : vec A r (k+n) + vec A r (k-n) = (2:ℝ) • vec A r k := by
    rw [plus,sub_eq_add_neg,plus,Int.cast_neg,neg_mul,neg_smul,two_smul]
    abel
  have hv := norm_add_le (vec A r (k+n)) (vec A r (k-n))
  rw [he,norm_smul,Real.norm_ofNat] at hv
  exact sub_nonneg.mpr hv

lemma gap_positive {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < gap (value A r) (2^n) 0 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (3*‖A.offset‖/r) (show (1:ℝ)<2 by norm_num)
  refine ⟨n,?_⟩
  have ha := norm_sub_le (vec A r (2^n)) A.offset
  rw [vec,add_sub_cancel_left,norm_smul,A.unit,mul_one,Real.norm_eq_abs,
    Int.cast_pow,Int.cast_ofNat,abs_of_pos (by positivity)] at ha
  rw [gap,zero_add,show value A r 0 = ‖A.offset‖ by simp [value,vec]]
  unfold value
  have hh : (2:ℝ)^n*r ≤ ‖vec A r (2^n)‖ + ‖A.offset‖ := by
    simpa only [vec,Int.cast_pow,Int.cast_ofNat] using ha
  linarith only [hh,(div_lt_iff₀ hr).mp hn,norm_nonneg (vec A r (0-2^n))]

lemma slope_bound {r : ℝ} (hr : 0 < r) (k : ℤ) : |slope (value A r) k| ≤ r := by
  have h : vec A r k - vec A r (k-1) = r • A.axis := by
    rw [vec,vec,Int.cast_sub,Int.cast_one]
    module
  unfold slope value
  refine (abs_norm_sub_norm_le ..).trans ?_
  rw [h,norm_smul,A.unit,Real.norm_eq_abs,abs_of_pos hr,mul_one]

end
end Ledger.Bend
