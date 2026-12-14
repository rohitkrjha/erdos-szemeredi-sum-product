import PrincipalFits

/- Chapter 7. If the correction length is too large to use the secondary estimates, the principal gain already makes the term negligible. These two alternatives cover every branch. -/
set_option autoImplicit false
set_option maxHeartbeats 1860000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {K B γ τ E₀ δ R : ℝ} {p : ℕ} {F : Fin (d+1) → X → ℝ}
    {u : Row d}

lemma Adequate.drop (h : Adequate K B R w) (hp : (n:ℝ) ≤ K*p) :
    R*n + (K*n-B*p) ≤ -22*w*n := by
  have z := h.1
  have y := h.2.1
  have t : 0 ≤ R+K+22*w := by linarith [Nat.cast_nonneg (α:=ℝ) w]
  linarith only [mul_le_mul_of_nonneg_left hp t,
    mul_le_mul_of_nonneg_right h.2.2.2 (Nat.cast_nonneg (α:=ℝ) p)]

lemma Branch.fit (h : Branch H w γ K B n P p F (b*n) (2*τ*n) n)
    (pay : Pays H D) (hg : 0 ≤ γ) (k : Adequate K B R w)
    (hw : 0 < w) (hn : 0 < n) (ht : τ ≤ 1)
    (hm : (Nat.card X:ℝ) ≤ exp (w*n:ℝ)) (hd : Terms (Fin d) (τ*n))
    (hu : u ∈ alg d) (e : |u 0-v| ≤ exp (-B*n))
    (q : ∀ j : Fin d, |u j.succ| ≤ exp n) (hv : |v| ≤ exp (R*n)) :
    Fit D n P (fun y => v*F 0 y) (w*n) ((1+b)*n) (5*τ*n) (-22*w*n) := by
  rcases le_total (K*p) (n:ℝ) with a|a
  · refine (h.secondary pay hg a hw ht hm hd q).adjust (h.principal k hu e) ?_
    have t : (1:ℝ) ≤ (w:ℝ)*n := by exact_mod_cast (show 1 ≤ w*n from mul_pos hw hn)
    linarith
  exact Fit.small (fun y => (abs_times hv (h.2.1 y)).trans (Real.exp_le_exp.mpr (k.drop a)))

end Ledger.Lift

end

