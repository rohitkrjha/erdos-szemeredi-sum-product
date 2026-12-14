import FullSegments

/- Exact lengths in the limiting segment and invariance under zero-distance changes of endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
variable {S R T : Type} {ι : Type*} {F : Filter ι} {q : ι → Tariff S} {p : Tariff S}

open Sum
variable {I : Type}

variable {a b x y : S} {v w : ℝ → S} {ε t s : ℝ}

lemma Tariff.gap_eq (h : p.gap a x = 0) (k : p.gap b y = 0) :
    p.gap a b = p.gap x y := by
  linarith only [h,k,p.gap_swap x a,p.gap_swap y b,p.gap_triangle a x b,
    p.gap_triangle x y b,p.gap_triangle x a y,p.gap_triangle a b y]

lemma Tariff.gap_diff (p : Tariff S) (a b x y : S) :
    |p.gap a b - p.gap x y| ≤ p.gap a x + p.gap b y := by
  rw [abs_le]
  constructor <;> linarith only [p.gap_swap x a,p.gap_swap y b,p.gap_triangle a x b,
    p.gap_triangle x y b,p.gap_triangle x a y,p.gap_triangle a b y]

namespace Track
variable (h : Arc p a b v)
include h
lemma from_start (hl : 0 ≤ t) (hr : t ≤ 1) :
    p.gap a (v t) = t*p.gap a b := by
  linarith only [h.left _ hl hr,h.right _ hl hr,p.gap_triangle a (v t) b]
lemma to_end (hl : 0 ≤ t) (hr : t ≤ 1) :
    p.gap (v t) b = (1-t)*p.gap a b := by
  linarith only [h.left _ hl hr,h.right _ hl hr,p.gap_triangle a (v t) b]
lemma length (hl : 0 ≤ t) (hm : t ≤ s) (hr : s ≤ 1) :
    p.gap (v t) (v s) = (s-t)*p.gap a b := by
  linarith only [h.along _ _ hl hm hr,h.from_start hl (hm.trans hr),
    h.from_start (hl.trans hm) hr,p.gap_triangle a (v t) (v s)]
lemma distance (ht : 0 ≤ t) (ht' : t ≤ 1) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    p.gap (v t) (v s) = |t-s| * p.gap a b := by
  rcases le_total t s with e|e
  · rw [h.length ht e hs',abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)]
  rw [p.gap_swap,h.length hs e ht',abs_of_nonneg (sub_nonneg.mpr e)]
lemma middle (hl : 0 ≤ t) (hm : t ≤ s) (hr : s ≤ 1) :
    p.Mid (v t) (v s) (v ((t+s)/2)) := by
  rw [Tariff.Mid,h.length hl hm hr,h.length hl (by linarith) (by linarith),
    h.length (by linarith) (by linarith) hr]
  constructor <;> ring
lemma at_zero : p.gap a (v 0) = 0 := by rw [h.from_start le_rfl zero_le_one,zero_mul]
lemma at_one : p.gap b (v 1) = 0 := by rw [p.gap_swap,h.to_end zero_le_one le_rfl];ring

end Track

end
end Ledger
