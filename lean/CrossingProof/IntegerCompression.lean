import CrossingProof.InductPanel
import CrossingProof.FinishPanel
import CrossingProof.PlanExists
import CrossingProof.Partition

/- Chapter 8. §8.4. Combine the certified separator and the bounded graph replacement for all sufficiently large scales. The panel family can be infinite, but every tested tuple is finite. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

open Grammar Filter
theorem sharp_compression (patch : PatchRule) (m z t : ℕ) :
    ∃ c : ℕ, ∀ᶠ s in Scale.large,
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a)), (∀ a, 0 < b a) →
        (∀ a, (S a).Small (s.B m) (s.B t)) →
          ∃ u : Compression s z t S, u.Sharp c := by
  let a := 2^(m+20000)
  obtain ⟨K,e,pos,sep⟩ := Separator.separator (100*a)
  obtain ⟨M,_,h⟩ := patch K
  let p : Params := ⟨a,K,M,Nat.pow_pos (by decide),pos⟩
  refine ⟨p.K+2+(t+50),?_⟩
  have π := p.plan m z t e rfl (h _ _ p.ML (p.ML.trans_le p.LH))
  filter_upwards [π] with s v
  intro A b S hb hs
  obtain ⟨u⟩ := v.iterate sep hb hs s.T le_rfl
  exact v.finish u

def HasCompression : Prop :=
  ∀ m z t : ℕ, 100 ≤ t →
    ∃ T, ∀ s : Scale, T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a)), (∀ a, 0 < b a) →
        (∀ a, (S a).Small (s.B m) (s.B t)) →
          Nonempty (Compression s z t S)

theorem patch_compression (patch : PatchRule) : HasCompression := by
  intro m z t _
  obtain ⟨c,h⟩ := sharp_compression patch m z t
  obtain ⟨u,a⟩ := Scale.threshold h
  refine ⟨u,?_⟩
  intro s hs A b S hb small
  obtain ⟨r,_⟩ := a s hs S hb small
  exact ⟨r⟩

end SumProductProof

end

