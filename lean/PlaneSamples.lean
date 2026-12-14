import CompactPlane

/- Choose uniformly accurate labels from a bounded part of the plane. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {D : Finset E} {x y : E} {a b ε δ R : ℝ}

structure Samples (E : Type) [NormedAddCommGroup E] (B ε : ℝ) where
  points : Finset E
  take : E → E
  mem : ∀ x, take x ∈ points
  close : ∀ x, ‖x‖ ≤ B → dist (take x) x ≤ ε

omit [NormedSpace ℝ E] in
lemma Samples.live (s : Samples E R ε) : s.points.Nonempty := ⟨_,s.mem 0⟩

lemma Stage.samples (d : Stage) (R : ℝ) (e : 0 < ε) : Nonempty (Samples d.E R ε) := by
  let : FiniteDimensional ℝ d.E := d.finite_plane
  let : ProperSpace d.E := FiniteDimensional.proper ℝ d.E
  obtain ⟨V,f,u⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall (0:d.E) R).totallyBounded ε e
  let L := insert (0 : d.E) f.toFinset
  have t (x : d.E) : ∃ y ∈ L, ‖x‖ ≤ R → dist y x ≤ ε := by
    by_cases hx : ‖x‖ ≤ R
    · obtain ⟨z,h⟩ := Set.mem_iUnion.mp (u (show x ∈ Metric.closedBall (0:d.E) R by simpa using hx))
      obtain ⟨hz,b⟩ := Set.mem_iUnion.mp h
      refine ⟨z,Finset.mem_insert_of_mem (f.mem_toFinset.mpr hz),fun _ => ?_⟩
      rw [dist_comm]
      exact (Metric.mem_ball.mp b).le
    exact ⟨0,Finset.mem_insert_self ..,fun h => (hx h).elim⟩
  choose s hs k using t
  exact ⟨⟨L,s,hs,k⟩⟩


end
end Ledger
