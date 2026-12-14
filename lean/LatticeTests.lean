import TotalDeficit

/- Finite local grid data supporting both price estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}

structure Net (p : Tariff E) (T : Pack E) where
  F : Grid →+ E
  v : E → Grid
  tests : Finset (Pack E)
  δ : ℝ
  M : ℝ
  C : ℝ
  pos : 0 < δ
  one : 1 ≤ M
  nn : 0 ≤ C
  lip : ∀ x, ‖F x‖ ≤ M * size x
  rad : ∀ W ∈ tests, ∀ a ∈ W.rangeSet, size (v a) ≤ M
  mod : ∀ W ∈ tests, W.modulus ≤ M
  close : ∀ W ∈ tests, (p.pull (F ∘ v)).cost W + δ ≤ p.cost W + 1
  force (q : Tariff Grid) (n : ℕ) (B : ℝ) : 0 ≤ B → tight q F (2*n+M) B →
    (∀ x, size x ≤ 2 * n → ∀ W ∈ tests, (localize q v x).cost W ≤ (p.pull (F ∘ v)).cost W + δ) →
    (n:ℝ)^2 * (p.cost T - 1) ≤ Work q v n T + C * (n * (2*B))

lemma lattice_norm (F : Grid →+ E) (x : Grid) :
    ‖F x‖ ≤ (‖F (1,0)‖ + ‖F (0,1)‖) * size x := by
  have e : F x = x.1 • F (1,0) + x.2 • F (0,1) := by
    rw [← map_zsmul,← map_zsmul,← map_add]
    congr 1
    ext <;> simp
  rw [e]
  apply (norm_add_le ..).trans
  simp only [← Int.cast_smul_eq_zsmul ℝ,norm_smul,Real.norm_eq_abs,size]
  nlinarith only [mul_nonneg (norm_nonneg (F (1,0))) (abs_nonneg (x.2:ℝ)),
    mul_nonneg (norm_nonneg (F (0,1))) (abs_nonneg (x.1:ℝ))]


end
end Ledger.Smooth
