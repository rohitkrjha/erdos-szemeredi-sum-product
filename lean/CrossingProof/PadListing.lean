import CrossingProof.ShortCircuit

/- Chapter 8. §8.6. Insert the short list into the fixed-width format. Pad only with zero postings to a fixed coordinate, chosen once for the alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
noncomputable section
open Classical
namespace SumProductProof.Soup

variable {s : Scale} {σ : Type}

namespace Listing
variable {A : Soup s} {c : Codec A.Coord} {D : Signals σ} {q : σ → A.Coord → ℤ}
variable (u : A.Listing c D q)

def embed : u.I ↪ Fin (fields s) :=
  (Finite.equivFin u.I).toEmbedding.trans (Fin.castLEEmb
    (u.count.trans (s.B_mono (by decide))))

def dest : Fin (fields s) → σ → A.Coord :=
  Function.extend u.embed u.dst (fun _ _ => Classical.arbitrary A.Coord)

def value : Fin (fields s) → σ → ℤ :=
  Function.extend u.embed u.amt (fun _ _ => 0)

def pad : A.Postings q where
  dst := u.dest
  amount := u.value
  small j t := by
    by_cases e : j ∈ Set.range u.embed
    · obtain ⟨i,rfl⟩ := e
      rw [value,u.embed.injective.extend_apply]
      exact (u.small i t).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))
    · rw [value,Function.extend_apply' _ _ _ e]
      exact Nat.zero_le _
  spec t := by
    rw [u.spec]
    apply Fintype.sum_of_injective u.embed u.embed.injective
    · intro j e
      rw [value,Function.extend_apply' _ _ j e,postAt_zero]
    intro i
    rw [dest,value,u.embed.injective.extend_apply,u.embed.injective.extend_apply]

lemma fixed (j) : c.Easy (smallArity s) D (bitBudget s) (u.dest j) ∧
    Digits (smallArity s) D (bitBudget s) (u.value j) := by
  by_cases e : j ∈ Set.range u.embed
  · obtain ⟨i,rfl⟩ := e
    rw [dest,value,u.embed.injective.extend_apply,u.embed.injective.extend_apply]
    exact ⟨u.slot i,u.bits i⟩
  rw [dest,value,Function.extend_apply' _ _ _ e,Function.extend_apply' _ _ _ e]
  exact ⟨.const _,.const _⟩
end Listing

end SumProductProof.Soup

end

