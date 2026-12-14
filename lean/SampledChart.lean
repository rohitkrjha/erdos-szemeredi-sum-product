import ApproximateLocations

/- Both chart conditions follow from the same finite anchor estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth.Net.Placed
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff E} {R : ℝ} {a : ℕ}
variable {S : Type} {w : Tariff S} {i : E → S} {g : Grid → S} {b : Grid → E} {L : Finset E}
variable (hp : Least p) (ha : 0 < a) (hm : 0 < m)
    (he : d.Safe ε) (u : d.Placed w i g b L m a ε R)
include hp ha hm he u

lemma chart : d.Chart (boost a (w.pull g)) m R := by
  refine ⟨u.metric hp ha hm he,?_⟩
  intro x hx W hW
  let y := fun t => x + m • d.v t
  have bnd (t : E) (ht : t ∈ W.rangeSet) : size (y t) ≤ R := by
    apply (size_add ..).trans
    rw [size_smul,mul_comm]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (d.rad W hW t ht) (by positivity))).trans hx
  have c : (0:ℝ) < a := by positivity
  have s := w.weighted_motion W (i ∘ b ∘ y) (g ∘ y) c (δ:=ε) (fun t ht => by
    rw [w.gap_swap]
    exact u.moves _ (bnd t ht))
  have l := u.stable.fees W hW (b ∘ y) fun t ht => u.anchors _ (bnd t ht)
  rw [Tariff.pull_twice] at l
  have r := p.weighted_motion W (d.loc (a*m) ∘ y) (b ∘ y) c (δ:=ε) (fun t ht => by
    rw [hp.metric,dist_comm]
    exact u.error _ (bnd t ht))
  have z : (a:ℝ) * (p.pull (d.loc (a*m) ∘ y)).cost W = (p.pull (d.F ∘ d.v)).cost W :=
    cost_ref hp d ha hm x W
  change (a:ℝ)*((w.pull g).pull y).cost W ≤ _
  rw [Tariff.pull_twice]
  linarith only [s,l,r,z,he.cost,mul_le_mul_of_nonneg_right (d.mod W hW) he.pos.le]


end
end Ledger.Smooth.Net.Placed
