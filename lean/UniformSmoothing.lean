import JumpJensen

/- Simultaneous smoothing of the occupied sites of one tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}
variable {S I : Type} {p : Tariff S} {g : Grid → S}
    {q : Tariff (Toss m (r*m) → S)}
    (h : Bary p (Toss m (r*m)) q) (hr : 0 < r) (hm : 0 < m)
variable {M : ℝ}

include h hr hm in
theorem transfer [Nonempty I] (o : S) (x : Grid) (v : I → Grid) (A : Pack I)
    (d : ∀ i ∈ A.rangeSet, size (v i) ≤ M)
    (e : ∀ t : Toss m (r*m), (p.pull (fun i => g (x + m • v i + noise t))).cost A ≤ C)
    (hb : 0 ≤ B) (l : ∀ i ∈ A.rangeSet, ∀ j : Toss m (r*m), p.gap (g (move x (v i) j)) o ≤ B)
    (t : ∀ i ∈ A.rangeSet, ∀ j : Toss m (r*m), p.gap (g (jump x (v i) j)) o ≤ B) :
    m * (q.pull (fun i => blurred m r g (x + v i))).cost A ≤ C + A.modulus*(4*M^2*B/r^2) := by
  have a : (m:ℝ) * (q.pull (trial m r g x ∘ v)).cost A ≤ C :=
    trial_bound x v (Menu.just (Tile.make A)) e h hr hm
  refine le_trans (q.weighted_motion A (trial m r g x ∘ v) _
    (by positivity : 0 < (m:ℝ)) ?_) (add_le_add a le_rfl)
  intro i hi
  rw [q.gap_swap]
  apply (couple h hr hm o x (v i) hb (l i hi) (t i hi)).trans
  have := size_nn (v i)
  gcongr
  exact d i hi


end
end Ledger.Smooth
