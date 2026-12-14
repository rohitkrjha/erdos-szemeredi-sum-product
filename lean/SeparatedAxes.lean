import ParallelShifts

/- Quantitative separation from the horizontal axis and positive definiteness. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

structure Rates (L V k : ℝ) : Prop where
  steep : k < L
  nn : 0 ≤ k
  rise : 0 < V

lemma Rates.hpos (r : Rates L V k) : 0 < L := r.nn.trans_lt r.steep

namespace Flat
variable (h : Flat p L V k) (r : Rates L V k)
include h

lemma across_origin (x t : ℝ) :
    |x| * L ≤ p.gap (x,t) 0 + |t| * V := by
  have b := p.gap_triangle (x,t) (0,0) (0,t)
  rw [h.horizontal,h.vertical,sub_zero,zero_sub,abs_neg] at b
  exact b

lemma above (x t : ℝ) : |t| * V ≤ p.gap (x,t) 0 + k*|x| := by
  have a := h.cross x 0 t 0
  rw [sub_zero,sub_zero] at a
  exact a

include r
lemma separation (x t : ℝ) :
    (L-k) * (|t| * V) ≤ (L+k) * p.gap (x,t) 0 := by
  linarith only [mul_le_mul_of_nonneg_left (h.above x t) r.hpos.le,
    mul_le_mul_of_nonneg_left (h.across_origin x t) r.nn]

lemma definite (a : XY) (e : p.gap a 0 = 0) : a = 0 := by
  rcases a with ⟨x,t⟩
  have m := h.separation r x t
  rw [e,mul_zero] at m
  have n : |t| * V ≤ 0 := (mul_le_mul_iff_right₀ (sub_pos.mpr r.steep)).mp (by rwa [mul_zero])
  have m' : |t| ≤ 0 := (mul_le_mul_iff_left₀ r.rise).mp (by rwa [zero_mul])
  have ht := abs_nonpos_iff.mp m'
  have l := h.across_origin x t
  rw [e,ht,abs_zero,zero_mul,zero_add] at l
  have hx : x = 0 := abs_nonpos_iff.mp ((mul_le_mul_iff_left₀ r.hpos).mp (by rwa [zero_mul]))
  exact Prod.ext hx ht

def altitude (L V k : ℝ) := (L+k)/((L-k)*V)

lemma offset (x : ℝ) : 1 ≤ p.gap (x,altitude L V k) 0 := by
  have a := h.separation r x (altitude L V k)
  have u := sub_pos.mpr r.steep
  have v := r.rise
  have w := add_pos_of_pos_of_nonneg r.hpos r.nn
  unfold altitude at a ⊢
  rw [abs_of_pos (by positivity)] at a
  apply (mul_le_mul_iff_right₀ w).mp
  convert a using 1
  field_simp
end Flat


end
end Ledger
