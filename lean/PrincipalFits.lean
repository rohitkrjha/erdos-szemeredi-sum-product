import SecondaryFits

/- Chapter 7. An integral trace equates the principal coordinate with the negative sum of the remaining coordinates modulo the guaranteed power of two. The lifted scalar has only one principal error. -/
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

def Adequate (K B R : ℝ) (w : ℕ) :=
  1 ≤ K ∧ 0 ≤ R ∧ K+23*w ≤ B ∧ K*(R+K+22*w) ≤ B

lemma Adequate.exists (hK : 1 ≤ K) (hR : 0 ≤ R) (w : ℕ) :
    ∃ B, Adequate K B R w :=
  ⟨max (K+23*w) (K*(R+K+22*w)),hK,hR,le_max_left ..,le_max_right ..⟩

lemma Branch.principal (h : Branch H w γ K B n P p F (b*n) (2*τ*n) n)
    (k : Adequate K B R w) (hu : u ∈ alg d) (e : |u 0-v| ≤ exp (-B*n)) (y : X) :
    Near (w*n) (-23*w*n) (v * F 0 y) (other u F y) := by
  obtain ⟨z,hz⟩ := ((h.1 y).scale hu).trace
  refine ⟨z,?_⟩
  have o : other u F y = -∑ j : Fin d, F j.succ y * u j.succ := by
    simp only [other,neg_mul,Finset.sum_neg_distrib]
    simp only [mul_comm]
  rw [← hz,o,Fin.sum_univ_succ]
  simp only [Pi.mul_apply]
  rw [show v * F 0 y - -∑ j : Fin d, F j.succ y * u j.succ -
      (F 0 y * u 0 + ∑ j : Fin d, F j.succ y * u j.succ) =
      (v-u 0)*F 0 y by ring]
  rw [abs_sub_comm] at e
  refine (abs_times e (h.2.1 y)).trans (Real.exp_le_exp.mpr ?_)
  have hK := k.1
  have t := k.2.2.1
  have q : 0 ≤ B := by linarith [Nat.cast_nonneg (α:=ℝ) w]
  linarith only [mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) n),
    mul_nonneg q (Nat.cast_nonneg (α:=ℝ) p)]

end Ledger.Lift

end

