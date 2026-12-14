import FullFamilyMinimum

/- Minimal prices realizing the full distance, and midpoint interpolation. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}

def Isometric (p : Tariff E) := ∀ a b, p.gap a b = dist a b
structure Least (p : Tariff E) : Prop where
  metric : Isometric p
  low (q : Tariff E) : Isometric q → (∀ A, q A ≤ p A) → p = q

omit [NormedSpace ℝ E] in
theorem Isometric.minimize (h : Isometric p) : ∃ q : Tariff E, Least q := by
  have g : FullFamily (Isometric (E := E)) := by
    refine ⟨fun s t => ⟨_,fun a e => (e s t).le⟩,?_⟩
    intro ι F _ q p lim e a b
    apply tendsto_nhds_unique_of_eventuallyEq (lim.gap _ _) tendsto_const_nhds
    exact Eventually.of_forall fun i => e i _ _
  obtain ⟨q,k,_,m⟩ := g.minimize (J := Menu E) (@Tariff.value E) (fun u j => u j) h
  exact ⟨q,k,fun a ha b => Tariff.ext (fun A => le_antisymm (m _ ha b A) (b A))⟩

lemma Isometric.mid (h : Isometric p) (a b : E) : p.Mid a b ((1/2 : ℝ) • (a+b)) := by
  have e : a - (1/2 : ℝ) • (a+b) = (1/2 : ℝ) • (a-b) := by module
  have f : (1/2 : ℝ) • (a+b) - b = (1/2 : ℝ) • (a-b) := by module
  simp only [Tariff.Mid,h _ _,dist_eq_norm,e,f,norm_smul,Real.norm_eq_abs]
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  constructor <;> ring


end
end Ledger
