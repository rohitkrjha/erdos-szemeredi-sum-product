import CrossingProof.AssemblyProperties
import CrossingProof.FamilyEstimate
import CrossingProof.BoundedGraph

/- Chapter 8. §8.4. Chapter 8 panel compression. The limit is uniform in the whole library, its repeated occurrences, the terminal bits, and the external shift. The hypotheses on the fixed positive integers and the upper bound on α may be dropped. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Classical
namespace SumProductProof

open Grammar Filter
theorem panel_compression (h : CrossingRule) (p z : ℕ) {α : ℝ} (a : 1/100 ≤ α) :
    ∃ c : ℕ, ∀ᶠ t₀ : ℕ in atTop,
      let l : ℕ := 2^(10000*t₀)
      let N : ℕ := 2^l
      ∀ {A : Type} {b : A → ℕ} (S : ∀ i, Slab (b i)), (∀ i, 0 < b i) →
        (∀ i, (S i).Small (l^p) (⌈(l:ℝ)^α⌉₊ / 4)) →
          Nonempty (Compressed l N z c α S) := by
  obtain ⟨c,hc⟩ := sharp_compression (patch_of_crossing h) (10000*p) (10000*z) (Scale.roundIndex α)
  refine ⟨c,?_⟩
  have ready := Scale.by_nat (hc.and (block_room (10000*p) c (Scale.roundIndex α)))
  filter_upwards [ready] with t ht
  obtain ⟨s,rfl,scale,room⟩ := ht
  rw [← s.B_eq 10000]
  dsimp only
  intro A b S hb small
  have bounds (i) : (S i).Small (s.B (10000*p)) (s.B (Scale.roundIndex α)) :=
    (small i).mono (s.L_pow p).le ((Nat.div_le_self _ 4).trans (s.power_input α))
  obtain ⟨g,u⟩ := scale S hb bounds
  refine real_parameters a u fun i => room ?_ u.fields
  have r : b i ≤ Nat.card (S i).V := by
    simpa using Nat.card_le_card_of_injective _ (S i).panel.root_injective
  exact r.trans (bounds i).size

end SumProductProof

end

