import TetherExtensions

/- Simultaneous extension over any visible relabeling, before taking rational closures. -/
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

abbrev Origins (j : ℕ) := Box (l.H*j)
def stamp (x : Grid) (z : E) : E ⊕ Grid := Sum.inr (x+l.d.v z)

structure Cheap (j : ℕ) (u : Tariff (E ⊕ Grid)) : Prop where
  panels : u.tile (l.tether j) ≤ (u.pull Sum.inl).tile l.reserve
  cost : ∀ x : l.Origins j, ∀ W ∈ l.d.tests,
    j * (u.pull (l.stamp (atGrid x))).cost W ≤ p.cost W + 1

theorem extend (hp : Least p) (hm : 0 < m) (h : l.Ready (w.pull i)) :
    ∃ z : Tariff (S ⊕ Grid), z.pull Sum.inl = w ∧ l.Cheap (l.a*m) (z.pull (Sum.map i id)) := by
  let : Nonempty S := ⟨i 0⟩
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero l.r := ⟨l.wide.1.ne'⟩
  obtain ⟨v,hv⟩ := w.means (l.Slots m)
  let f : (S ⊕ Grid) → (l.Slots m → S) := Sum.elim (fixed _) (l.assignment i m)
  let z := v.pull f
  have k : z.pull Sum.inl = w := by
    unfold z
    rw [Tariff.pull_twice]
    exact hv.keep
  refine ⟨z,k,?_,?_⟩
  · have a : (z.pull (Sum.map i (id : Grid → Grid))).pull Sum.inl = w.pull i := by
      rw [Tariff.pull_twice,show Sum.map i (id : Grid → Grid) ∘ Sum.inl =
        Sum.inl ∘ i from rfl,← Tariff.pull_twice,k]
    rw [a]
    have g : f ∘ Sum.map i (id : Grid → Grid) = Sum.elim (fixed _ ∘ i) (l.assignment i m) :=
      funext fun x => by cases x <;> rfl
    unfold z
    rw [Tariff.pull_twice,g]
    exact l.sampled_tether hm i hv
  intro x W hW
  unfold z
  rw [Tariff.pull_twice,Tariff.pull_twice]
  exact l.upper hp hm h hv (size_index x) W hW


end
end Ledger.Smooth.Layout
