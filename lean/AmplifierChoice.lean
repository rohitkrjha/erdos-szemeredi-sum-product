import AnchorBudget
import PlacedExtension
import PriceSeparationGate

/- A fixed separator for all subsequent grid resolutions. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}
variable {c : E} {u : Tariff (E ⊕ Grid)}
open Menu
open scoped Pointwise
variable {A : ℕ}

def Rate := (l.H:ℝ)^2 * (p.cost T - 2)

abbrev Choice (A : ℕ) := Gate p (just l.reserve ^ A) (just l.loose ^ A) l.Rate l.Ready

omit [NormedSpace ℝ E] in
lemma size_rate (h : 3 ≤ p.cost T) : 1 ≤ l.Rate := by
  have b : (1:ℝ) ≤ l.H := by exact_mod_cast l.side.1
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ b) (by linarith)

omit [NormedSpace ℝ E] in
theorem choose_gate (h : 3 ≤ p.cost T) (A : ℕ) : Nonempty (l.Choice A) := by
  let R := just l.reserve ^ A
  let L := just l.loose ^ A
  let U := R*L*just (Tile.make T)
  have pu : 0 < p U := by
    unfold U
    rw [p.times]
    exact add_pos_of_nonneg_of_pos (p.positive _) (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) h)
  apply make_gate l.nearby pu (l.size_rate h)
  · intro q
    unfold U R L
    rw [q.times,q.times]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (q.positive _)) (q.positive _)
  intro q
  unfold U R L
  rw [q.times,q.times]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (q.positive _)) (q.positive _)

def cells (j : ℕ) : Tile (E ⊕ Grid) :=
  ∏ x : l.Origins j, Tile.send (l.stamp (atGrid x)) (Tile.make T)
def fieldTile (A j : ℕ) := l.cells j * l.tether j ^ (A*j)

omit [NormedSpace ℝ E] in
lemma cells_cost (u : Tariff (E ⊕ Grid)) (j : ℕ) :
    u.tile (l.cells j) = Work (u.pull Sum.inr) l.d.v (l.H*j) T := by
  rw [cells,u.tile_prod]
  unfold Work
  apply Finset.sum_congr rfl
  intro x _
  unfold localize
  rw [Tariff.pull_twice,Tariff.cost,Tariff.pull_tile]
  rfl


end
end Ledger.Smooth.Layout
