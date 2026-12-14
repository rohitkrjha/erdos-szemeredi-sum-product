import RefineSimulation

/- Chapter 7. Perform the final substitution at the higher accuracy required to multiply by short dyadic coefficients. The total rate is at most nine times the initial rate. -/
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

lemma use_affordable (h : ∀ᶠ n : ℕ in atTop, Run D G n (p*n+1) (k*n) (exp (8*τ*n)))
    (hg : Affordable G C) (ht : 8*τ ≤ log 2) (hx : 0 < τ) (he : 9*τ ≤ ε) :
    Prepared D C ε p := by
  obtain ⟨E,hE,b,hb⟩ := hg.prepared hx (p+k+2)
  refine ⟨E,hE,k+b,?_⟩
  filter_upwards [h,hb,eventually_ge_atTop 1] with n hn q hp X _ P f u
  have a : p*n+1+n+k*n ≤ (p+k+2)*n := by rw [Nat.add_mul,Nat.add_mul];omega
  have y := (hn _ P f u).sub (s:=exp (τ*n)) (c:=b*n) (terms_bits ht n)
    (Real.exp_pos _).le (fun v t => (q _ P v t).weaken (Finset.Subset.refl _) a le_rfl le_rfl)
  rw [Nat.add_mul]
  refine y.weaken (Finset.Subset.refl E) le_rfl le_rfl ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) n)]

lemma allowance (he : 0 < ε) :
    ∃ τ, 0 < τ ∧ τ ≤ 1 ∧ 8*τ ≤ log 2 ∧ 9*τ ≤ ε := by
  let τ := min (ε/9) (log 2/8)
  have l : τ ≤ ε/9 := min_le_left ..
  have r : τ ≤ log 2/8 := min_le_right ..
  exact ⟨τ,lt_min (by positivity) (div_pos (Real.log_pos (by norm_num)) (by norm_num)),
    by linarith [Real.log_two_lt_d9],by linarith,by linarith⟩

end Ledger.Lift

end

