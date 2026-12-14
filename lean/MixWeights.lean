import Mathlib

/- The four endpoint bounds need not be actual prices. Capping the
two row differences from above or below halves their difference, with
no increase in either diagonal entry. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

def mix (η h k l m : ℝ) := (h+m)/2 + η*((l-m)-(h-k))

def pivot (h k l m : ℝ) := ((h-k)+(l-m))/2

lemma mix_quarter (h k l m : ℝ) : mix (1/4) h k l m = ((h+k)/2 + (l+m)/2)/2 := by
  unfold mix
  ring

lemma mix_gain (η h k l m r : ℝ) :
    mix η (h+r) (k+r) (l+r) (m+r) = mix η h k l m + r := by
  unfold mix
  ring

lemma mix_scale (η h k l m v : ℝ) :
    mix η (v*h) (v*k) (v*l) (v*m) = v*mix η h k l m := by
  unfold mix
  ring

lemma mix_up (η h k l m r : ℝ) :
    mix η (min h (k+pivot h k l m)+r) (k+r)
      (min l (m+pivot h k l m)+r) (m+r) ≤ mix (η/2) h k l m + r := by
  rw [mix_gain]
  unfold pivot mix
  rcases le_total (h-k) (l-m) with e|e
  · rw [min_eq_left (by linarith only [e] : h ≤ k+((h-k)+(l-m))/2),
      min_eq_right (by linarith only [e] : m+((h-k)+(l-m))/2 ≤ l)]
    exact le_of_eq (by ring)
  rw [min_eq_right (by linarith only [e] : k+((h-k)+(l-m))/2 ≤ h),
    min_eq_left (by linarith only [e] : l ≤ m+((h-k)+(l-m))/2)]
  linarith only [e]

lemma mix_down (η h k l m r : ℝ) :
    mix η (h+r) (min k (h-pivot h k l m)+r)
      (l+r) (min m (l-pivot h k l m)+r) ≤ mix (η/2) h k l m + r := by
  rw [mix_gain]
  unfold pivot mix
  rcases le_total (h-k) (l-m) with e|e
  · rw [min_eq_right (by linarith only [e] : h-((h-k)+(l-m))/2 ≤ k),
      min_eq_left (by linarith only [e] : m ≤ l-((h-k)+(l-m))/2)]
    exact le_of_eq (by ring)
  rw [min_eq_left (by linarith only [e] : k ≤ h-((h-k)+(l-m))/2),
    min_eq_right (by linarith only [e] : l-((h-k)+(l-m))/2 ≤ m)]
  linarith only [e]


end
end Ledger
