import PriceWindow

/- Relabeling samples and rescaling all prices preserve the simultaneous mean. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Bary
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J : Type} {p q : Tariff S} {V : Tariff S → Prop}
    {ε δ : ℝ}
variable [Fintype J] {w : Tariff (J → S)} (h : Bary p J w)
include h

lemma change_sites (f : I → S) :
    Bary (p.pull f) J (w.pull (fun u : J → I => f ∘ u)) where
  keep := by
    rw [Tariff.pull_twice,show ((fun u : J → I => f ∘ u) ∘ fixed J) =
      fixed J ∘ f from rfl,← Tariff.pull_twice,h.keep]
  symmetric x e := by
    rw [Tariff.pull_gap]
    exact h.symmetric (f ∘ x) e
  jensen g A := by
    simp only [Tariff.pull_twice]
    exact h.jensen (fun i => f ∘ (g i)) A

lemma scale (c : ℝ) (hc : 0 ≤ c) :
    Bary (p.scale c hc) J (w.scale c hc) where
  keep := by
    apply Tariff.ext
    intro A
    change c * w.pull (fixed J) A = c * p A
    rw [h.keep]
  symmetric x e := by rw [Tariff.scale_gap,h.symmetric,mul_zero]
  jensen f A := by
    change _ * (c*w.pull f A) ≤ ∑ j, c*p.pull (fun i => f i j) A
    rw [← Finset.mul_sum,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.jensen f A) hc


end
end Ledger.Bary
