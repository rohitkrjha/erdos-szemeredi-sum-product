import StandingWidth

/- Use both orientations of the drawing. Only a lower bound for
the sum of the widths of a triangle and its reflection is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {A : Source} {g t : ℝ}

def profit (A : Source) (u v : A.E) (g t : ℝ) :=
  A.book.width {0,u+t • v,(2+g) • u}
    + A.book.width {0,(2:ℝ) • u+t • v,u+t • v} - (‖u+t • v‖+1) - (2+g)

def reach {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) (g t : ℝ) :=
  ‖(1+g) • u - t • v‖ + ‖(2:ℝ) • u + t • v‖ - (3+g)

lemma reflected {u : A.E} (hu : ‖u‖ = 1) (v : A.E) (hg : 1 ≤ g) (t : ℝ) :
    reach u v g t ≤ profit A u v g t + profit A (-u) (-v) g t := by
  have h := A.ready.triangle 0 (u+t • v) ((2+g) • u)
  have k := A.ready.triangle 0 ((2:ℝ) • u+t • v) (u+t • v)
  have a : dist (u+t • v) ((2+g) • u) = ‖(1+g) • u - t • v‖ := by
    rw [dist_comm,dist_eq_norm,show (2+g) • u - (u+t • v) = (1+g) • u - t • v by module]
  have b : dist ((2+g) • u) 0 = 2+g := by
    rw [dist_zero_right,norm_smul,hu,Real.norm_eq_abs,abs_of_nonneg (by linarith),mul_one]
  have c : dist ((2:ℝ) • u+t • v) (u+t • v) = 1 := by
    rw [dist_eq_norm,add_sub_add_right_eq_sub,two_smul,add_sub_cancel_right,hu]
  rw [a,b,dist_zero_left,neg_zero] at h
  rw [c,dist_zero_left,dist_zero_right,neg_zero] at k
  unfold profit reach
  rw [smul_neg,smul_neg,smul_neg,← neg_add,← neg_add,norm_neg]
  linarith only [h,k]

end
end Ledger.Bend
