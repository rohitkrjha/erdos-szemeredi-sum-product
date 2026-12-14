import PruneGrades

/- Chapter 7. For a branch with modest correction length, approximate the sum over all secondary coordinates with one fixed modulus and a common exponential budget. -/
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

def other (u : Row d) (F : Fin (d+1) → X → ℝ) (y : X) :=
  ∑ i : Fin d, -(u i.succ) * F i.succ y

lemma Branch.secondary (h : Branch H w γ K B n P p F (b*n) (2*τ*n) n)
    (pay : Pays H D) (hg : 0 ≤ γ) (hk : K*p ≤ n)
    (hw : 0 < w) (ht : τ ≤ 1) (hm : (Nat.card X:ℝ) ≤ exp (w*n:ℝ))
    (hd : Terms (Fin d) (τ*n)) (hu : ∀ j : Fin d, |u j.succ| ≤ exp n) :
    Fit D n P (other u F) (w*n) ((1+b)*n) (5*τ*n) (-23*w*n) := by
  have e (j : Fin d) : |-(u j.succ)| ≤ exp n := by rw [abs_neg]; exact hu _
  have z := Fit.sum hd (fun j => (h.2.2 j).fit pay hg hm (e j) (w*n))
  refine z.enlarge (le_of_eq (by ring)) (le_of_eq (by ring)) ?_
  have h1 := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) n)
  have h2 : (n:ℝ) ≤ w*(n:ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hw
  unfold saving
  linarith only [hk,h1,h2]

end Ledger.Lift

end

