import MinimalityTests

/- A finite lower estimate, linear in the deficits of the measured distances. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Least
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] {p q : Tariff E} {T : Pack E} {t : ℝ}

theorem deficits (h : Least p) (T : Pack E) (ht : 0 < t) :
    ∃ (D : Finset (Pack E)) (L : Finset (E × E)) (δ A : ℝ), 0 < δ ∧ 0 ≤ A ∧
      ∀ q : Tariff E, (∀ U ∈ D, q.cost U ≤ p.cost U + δ) →
        p.cost T ≤ q.cost T + t + A * ∑ a ∈ L, (dist a.1 a.2 - q.gap a.1 a.2) := by
  obtain ⟨D,L,b,hb,u⟩ := h.finite_tests T (half_pos ht)
  let A := p.cost T / b
  have ha : 0 ≤ A := div_nonneg (p.cost_pos T) hb.le
  let η := min b (t/2 / (A * L.card + 1))
  have e : 0 < η := by unfold η; positivity
  have eb : η ≤ b := min_le_left _ _
  have k : A * (L.card * η) ≤ t/2 := by
    have k := (le_div_iff₀ (by positivity : 0 < A * L.card + 1)).mp
      (min_le_right b (t/2 / (A * L.card + 1)))
    change η * _ ≤ _ at k
    linarith
  let edge := fun a : E × E => (Tile.edge a.1 a.2 (Fin 2)).read
  have r : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨D ∪ L.image edge,L,min b (η * log 2),A,by positivity,ha,?_⟩
  intro q H
  have w (a : E × E) (hL : a ∈ L) : 0 ≤ dist a.1 a.2 - q.gap a.1 a.2 + η := by
    have z := (H (edge a) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hL))).trans
      (add_le_add le_rfl (min_le_right _ _))
    simp only [edge,Tariff.cost,Tile.make_read,Tariff.edge_width,h.metric _ _] at z
    rw [← add_mul] at z
    linarith only [(mul_le_mul_iff_left₀ r).mp z]
  let c := fun a : E × E => dist a.1 a.2 - q.gap a.1 a.2 + η
  suffices g : p.cost T ≤ q.cost T + t/2 + A * ∑ a ∈ L, c a by
    simp only [c,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at g
    linarith only [g,k]
  by_cases m : ∀ a ∈ L, |q.gap a.1 a.2 - dist a.1 a.2| ≤ b
  · exact (u q (fun U hU => (H U (Finset.mem_union_left _ hU)).trans
      (add_le_add le_rfl (min_le_left _ _))) m).trans
        (le_add_of_nonneg_right (mul_nonneg ha (Finset.sum_nonneg w)))
  push Not at m
  obtain ⟨a,hl,hg⟩ := m
  have y : b ≤ c a := by
    unfold c
    rcases lt_abs.mp hg with y|y <;> linarith only [y,e,w a hl,eb]
  have z := mul_le_mul_of_nonneg_left (y.trans (Finset.single_le_sum (f:=c) w hl)) ha
  rw [show A*b = p.cost T from div_mul_cancel₀ _ hb.ne'] at z
  linarith only [z,q.cost_pos T,ht]


end
end Ledger.Least
