import UniformSmoothing

/- A bounded error potential transfers any norming functional to the measured geometry. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Type} {p : Tariff S} {g : Grid → S} {F : Grid →+ E} {K : Finset Grid}

lemma potential (k : K.Nonempty) (hb : 0 ≤ B)
    (bound : ∀ y ∈ K, ∀ z ∈ K, dist (F y) (F z) ≤ p.gap (g y) (g z) + B)
    (u v : Grid) :
    ∃ e : Grid → ℝ, (∀ y, |e y| ≤ B) ∧ ∀ x : Grid, x+u ∈ K → x+v ∈ K →
      dist (F u) (F v) - p.gap (g (x+u)) (g (x+v)) ≤ e (x+v) - e (x+u) := by
  obtain ⟨l,hl,hv⟩ := exists_dual_vector'' ℝ (F u - F v)
  let a := fun (x y : Grid) => l (F y) - p.gap (g y) (g x)
  let b := fun x => K.sup' k (a x)
  let e := fun x => if x ∈ K then b x - l (F x) else 0
  refine ⟨e,?_,?_⟩
  · intro x
    by_cases m : x ∈ K
    · simp only [e,ite_eq_left m]
      apply abs_le.mpr
      constructor
      · have d : a x x ≤ b x := Finset.le_sup' (a x) m
        simp only [a,p.gap_self] at d
        linarith
      rw [sub_le_iff_le_add]
      apply Finset.sup'_le
      intro y hy
      have d := l.le_opNorm (F y - F x)
      rw [Real.norm_eq_abs,map_sub] at d
      have j := ((le_abs_self _).trans d).trans
        (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
      rw [one_mul,← dist_eq_norm] at j
      unfold a
      linarith only [j,bound y hy x m]
    simpa [e,m] using hb
  intro x hx hy
  have d : b (x+u) ≤ b (x+v) + p.gap (g (x+u)) (g (x+v)) := by
    apply Finset.sup'_le
    intro y h
    have c : a (x+v) y ≤ b (x+v) := Finset.le_sup' (a (x+v)) h
    unfold a at c ⊢
    linarith only [c,p.gap_triangle (g y) (g (x+u)) (g (x+v))]
  change l (F u - F v) = ‖F u - F v‖ at hv
  simp only [e,ite_eq_left hx,ite_eq_left hy,dist_eq_norm,← hv,map_sub,map_add]
  linarith only [d]


end
end Ledger.Smooth
