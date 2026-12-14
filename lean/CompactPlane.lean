import PanelWidth

/- Compactness and a uniform bound for all finite labels in a ball. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Stage
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {D : Finset E} {x y : E} {a b ε δ R : ℝ}

variable (d : Stage)

lemma finite_plane : FiniteDimensional ℝ d.E := by
  let f : (ℝ × ℝ) →ₗ[ℝ] d.E :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight d.axis + (LinearMap.snd ℝ ℝ ℝ).smulRight d.offset
  exact FiniteDimensional.of_surjective f fun x => by
    obtain ⟨s,t,w⟩ := d.spans x
    exact ⟨(s,t),w⟩

lemma coordinates (s t : ℝ) :
    |t| ≤ ‖s • d.axis + t • d.offset‖ ∧
    |s| ≤ (1+‖d.offset‖) * ‖s • d.axis + t • d.offset‖ := by
  have e : |t| ≤ ‖s • d.axis + t • d.offset‖ := by
    by_cases h : t=0
    · rw [h,abs_zero]; exact norm_nonneg _
    have g : s • d.axis + t • d.offset = t • (d.offset + (s/t) • d.axis) := by
      rw [smul_add,smul_smul,mul_div_cancel₀ _ h,add_comm]
    rw [g,norm_smul,Real.norm_eq_abs]
    exact le_mul_of_one_le_right (abs_nonneg _) (d.sep _)
  refine ⟨e,?_⟩
  have a := norm_sub_le (s • d.axis + t • d.offset) (t • d.offset)
  rw [add_sub_cancel_right,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,d.unit] at a
  linarith only [a,mul_le_mul_of_nonneg_right e (norm_nonneg d.offset)]

def panelFactor := 2 + 4 * ‖d.offset‖

lemma factor_pos : 0 < d.panelFactor := by unfold panelFactor; positivity

lemma small_panel {p : Tariff d.E} (h : Least p) {D : Finset d.E} {z : d.E}
    (ne : D.Nonempty) (k : ∀ x ∈ D, dist x z ≤ R) :
    p.width D ≤ d.panelFactor * R := by
  have b (x : d.E) (hx : x ∈ D) : ∃ s t : ℝ, |s| ≤ (1+‖d.offset‖)*R ∧
      |t| ≤ R ∧ s • d.axis + t • d.offset = x-z := by
    obtain ⟨s,t,e⟩ := d.spans (x-z)
    have a := d.coordinates s t
    rw [e,← dist_eq_norm] at a
    exact ⟨s,t,a.2.trans (mul_le_mul_of_nonneg_left (k _ hx) (by positivity)),a.1.trans (k _ hx),e⟩
  apply (h.rectangle_width d.axis d.offset z ne b).trans_eq
  rw [d.unit,panelFactor]
  ring


end
end Ledger.Stage
