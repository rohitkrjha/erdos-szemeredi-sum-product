import FinalRounding

/- Chapter 7. Apply the trace comparison to the actual output of the first simulation. Only the dimension of the prescribed input is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {p c L k : ℕ} {τ ε : ℝ} {f : X → ℤ} {A C : Menu S}
variable {G : Finset (ℕ × Tile S)}

def Works (D E : Finset (ℕ × Tile S)) (p c : ℕ) (τ : ℝ) :=
  ∀ᶠ n : ℕ in atTop, Run D E n (p*n) (c*n) (exp (τ*n))

lemma Refit.apply (h : Refit E G w c b τ) (hd : FitsWord D d)
    (q : Works D E (p+3) c τ) (hg : Affordable G C)
    (hw : p+3 ≤ w) (hs : d ≤ w) (ht : 8*τ ≤ log 2) (hu : τ ≤ 1) (hx : 0 < τ) :
    ∃ j : ℕ, ∀ᶠ n : ℕ in atTop, Run D G n (p*n+1) (j*n) (exp (8*τ*n)) := by
  obtain ⟨A,hA⟩ := hg.funded
  obtain ⟨L,hL⟩ := hA.output_bound
  obtain ⟨k,hk⟩ := rate_bound b
  refine ⟨p+L+k+4,?_⟩
  filter_upwards [h,q,eventually_gt_atTop 0] with n hn qn hp
  apply run_of_packs (Real.one_le_exp (by positivity))
  intro U he
  have hU := hd.word he
  rw [dim_make] at hU
  have hm := hU.trans ((Dyad.mono (Nat.mul_le_mul_right n hs)).trans (size_bits w n))
  obtain ⟨I,F,u,x,t,j,z,o⟩ := qn _ _ _ (outputs_pack.mpr he)
  have a (i : I) := hn _ U.B (x i) (u i) hm (z i) ((j i).1.trans (size_bits c n))
  have v := Fit.sum (show Terms I (τ*n) from t) a
  have e : τ ≤ (w:ℝ) := hu.trans (by exact_mod_cast (show 1 ≤ w by omega))
  have l : τ*n + -20*w*n ≤ -19*w*(n:ℝ) := by
    linarith only [mul_le_mul_of_nonneg_right e (Nat.cast_nonneg (α:=ℝ) n)]
  exact (v.enlarge le_rfl (le_of_eq (by ring : τ*n+7*τ*n = 8*τ*n)) l).round
    o hp hw ht (hk n) (fun _ k => hL k)

end Ledger.Lift

end

