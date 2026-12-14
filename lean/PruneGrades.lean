import SumFits

/- Chapter 7. Use nonnegative grades in the affordable alphabet. Negative grades are small in the real norm, even after multiplying by a real scalar. The scalar is applied before taking any modular error. -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]

lemma Spectrum.fit {γ A M u : ℝ} (h : Spectrum H n P x γ b r A)
    (p : Pays H D) (hg : 0 ≤ γ) (hm : (Nat.card X:ℝ) ≤ exp M)
    (q : |u| ≤ exp g) (a : ℕ) :
    Fit D n P (fun y => u*x y) a (g+b) (r+r) (r+(g+(M+A))) := by
  obtain ⟨I,F,z,f,hi,hf,hs,e⟩ := h
  have h0 (i) : Fit D n P (fun y => u*f i y) a (g+b) r (g+(M+A)) := by
    rcases le_total 0 (z i) with he|he
    · exact (hf i).paid p he q
    apply Fit.small
    intro y
    refine abs_times q ((hs i y).trans ?_)
    rw [Real.exp_add M]
    refine mul_le_mul hm (Real.exp_le_exp.mpr (add_le_of_nonpos_right ?_))
      (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_nonpos_of_nonneg_of_nonpos hg (by exact_mod_cast he)
  have w : (fun y => u*x y) = fun y => ∑ i, u*f i y := by
    ext y
    rw [e,Finset.mul_sum]
  rw [w]
  exact Fit.sum hi h0

end Ledger.Lift

end

