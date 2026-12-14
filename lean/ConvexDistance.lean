import LengthsOnSegments
import BoundedMidpointFunctions

/- Convexity along parametrized segments. No ambient topological or linear structure on the sites is required. -/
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

namespace Track
variable (h : Arc p a b v)
include h

lemma joint (k : Arc p x y w) (hl : 0 ≤ t) (hr : t ≤ 1) :
    p.gap (v t) (w t) ≤ (1-t)*p.gap a x + t*p.gap b y := by
  refine convex_interval (G:=fun s => p.gap (v s) (w s)) (c:=p.gap a b+p.gap a x+p.gap x y)
    (p.gap_pos ..) (p.gap_pos ..) (Tariff.gap_eq h.at_zero k.at_zero).ge
    (Tariff.gap_eq h.at_one k.at_one).ge (fun s _ _ => ?_)
    (fun s t hs e ht => (h.middle hs e ht).joint (k.middle hs e ht)) hl hr
  linarith only [p.gap_swap (v s) a,h.bounded s,k.bounded s,
    p.gap_triangle (v s) a (w s),p.gap_triangle a x (w s)]

lemma from_point (z : S) (t : ℝ) : p.gap (v t) z ≤ p.gap a b + p.gap a z := by
  exact (p.gap_triangle _ a z).trans (add_le_add_left
    ((p.gap_swap ..).trans_le (h.bounded _)) _)

lemma chord (z : S) {l r : ℝ} (hl : 0 ≤ l) (hle : l ≤ r) (hr : r ≤ 1)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    p.gap (v ((1-t)*l+t*r)) z ≤ (1-t)*p.gap (v l) z + t*p.gap (v r) z := by
  let f (t : ℝ) := (1-t)*l+t*r
  refine convex_interval (G:=fun t => p.gap (v (f t)) z) (c:=p.gap a b+p.gap a z)
    (p.gap_pos ..) (p.gap_pos ..) (by simp [f]) (by simp [f]) (fun _ _ _ => h.from_point z _)
    (fun s u hs e h' => ?_) ht hu
  have m (i j : ℝ) (hij : i ≤ j) : f i ≤ f j := by
    unfold f
    linarith only [mul_nonneg (sub_nonneg.mpr hij) (sub_nonneg.mpr hle)]
  have a : 0 ≤ f s := hl.trans (by simpa [f] using m 0 s hs)
  have b : f u ≤ 1 := le_trans (by simpa [f] using m u 1 h') hr
  rw [show f ((s+u)/2) = (f s + f u)/2 by unfold f;ring]
  exact (h.middle a (m s u e) b).joint (p.same_mid z)

end Track

end
end Ledger
