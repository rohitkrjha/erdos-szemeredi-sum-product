import BoundedPotential

/- The average distance lost along a fixed displacement is controlled by the boundary of the box. -/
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

lemma drift (k : K.Nonempty) (hb : 0 ≤ B)
    (bound : ∀ y ∈ K, ∀ z ∈ K, dist (F y) (F z) ≤ p.gap (g y) (g z) + B)
    (u v : Grid) (n : ℕ)
    (a : ∀ i : Box n, atGrid i + u ∈ K) (b : ∀ i : Box n, atGrid i + v ∈ K) :
    (∑ i : Box n, (dist (F u) (F v) - p.gap (g (atGrid i+u)) (g (atGrid i+v)))) ≤
       size (v-u) * (n * (2*B)) := by
  obtain ⟨e,m,d⟩ := potential k hb bound u v
  have w := (abs_le.mp (first m n u (v-u))).2
  rw [show u + (v-u) = v by abel] at w
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => d _ (a i) (b i))
  rw [Finset.sum_sub_distrib]
  simpa only [sweep,add_comm u,add_comm v] using w


end
end Ledger.Smooth
