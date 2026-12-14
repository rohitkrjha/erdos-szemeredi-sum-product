import LatticeTests
import RoundedTests

/- Existence of a grid test suite containing any prescribed finite list of tensors. -/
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

lemma net (hp : Least p) (he : Fine E) (T : Pack E) (U : Finset (Pack E)) :
    ∃ d : Net p T, U ⊆ d.tests := by
  obtain ⟨F,v,D,L,δ,A,hδ,hA,ud,f,k⟩ := rounded_tests hp he T U
  have r : ∀ᶠ M : ℝ in atTop, ∀ W ∈ D, ∀ a ∈ W.rangeSet, size (v a) ≤ M :=
    (eventually_all_finset _).mpr fun W _ => (eventually_all_finset _).mpr
      fun _ _ => eventually_ge_atTop _
  have m : ∀ᶠ M : ℝ in atTop, ∀ W ∈ D, W.modulus ≤ M :=
    (eventually_all_finset _).mpr fun _ _ => eventually_ge_atTop _
  have b : ∀ᶠ M : ℝ in atTop, ∀ a ∈ L, size (v a.1) ≤ M ∧ size (v a.2) ≤ M :=
    (eventually_all_finset _).mpr fun _ _ =>
      (eventually_ge_atTop _).and (eventually_ge_atTop _)
  obtain ⟨M,⟨⟨⟨hr,hm⟩,hb⟩,hu⟩,hl⟩ :=
    ((((r.and m).and b).and (eventually_ge_atTop 1)).and
      (eventually_ge_atTop (‖F (1,0)‖ + ‖F (0,1)‖))).exists
  let C := A * ∑ a ∈ L, size (v a.2 - v a.1)
  have hc : 0 ≤ C := mul_nonneg hA (Finset.sum_nonneg fun _ _ => size_nn _)
  refine ⟨⟨F,v,D,δ,M,C,hδ,hu,hc,fun x => (lattice_norm F x).trans
    (mul_le_mul_of_nonneg_right hl (size_nn _)),hr,hm,f,?_⟩,ud⟩
  intro q n B hB w e
  exact accumulation (fun x hx => k _ (e x hx)) hA (zero_le_one.trans hu) hB w hb


end
end Ledger.Smooth
