import ScalarLift

/- Chapter 7. The trace estimate holds on every output array, including a zero table, and for every bounded incoming multiplier. Its alphabet meets the visible price bound. -/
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

def Refit (D E : Finset (ℕ × Tile S)) (w : ℕ) (R b τ : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ (X : Type) [Finite X] (P : Board S X) (f : X → ℤ) (v : ℝ),
    (Nat.card X:ℝ) ≤ exp (w*n:ℝ) → Outputs D n P f → |v| ≤ exp (R*n) →
    Fit E n P (fun y => v*(f y:ℝ)) (w*n) (b*n) (7*τ*n) (-20*w*n)

lemma Ready.refit {T : Type} {i : S → T} {g : Stretch i} {C : Menu S}
    (h : Ready D g C w K) (hw : 0 < w) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hR : 0 ≤ R) :
    ∃ E, Affordable E C ∧ ∃ b, Refit D E w R b τ := by
  obtain ⟨B,k⟩ := Adequate.exists h.1 (by linarith [h.1] : 0 ≤ R+K) w
  obtain ⟨E₀,δ,d,hB,hδ,hs,H,p,b,hf⟩ := h.full hw ht B
  obtain ⟨A,ha,e⟩ := p.group (tax_nonneg g)
  refine ⟨A,ha,1+b,?_⟩
  filter_upwards [hs,hf,eventually_gt_atTop 0,fixed_count ht d] with
    n hs q hn t X _ P f v hm u hv
  obtain ⟨m,he⟩ := hs
  have hd : Terms (Fin d) (τ*n) := by simpa [Terms] using t
  by_cases l : f = 0
  · subst f
    exact Fit.small (by intro y; simp [Real.exp_nonneg])
  exact (q _ (u l)).fit (U:=⟨X,P,f,l⟩) e g.damp k hw hn ht' hm hd he hB hδ hv

end Ledger.Lift

end

