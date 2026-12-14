import CrossingProof.ShortCircuit

/- Chapter 8. §8.6. The joint cost, even paying for the row test, key, ordinary and external outputs separately, is below ℓ²⁰⁰. Two extra sign bits still leave less than ℓ³⁰ bits per word. -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
noncomputable section
open Classical
namespace SumProductProof.Soup

variable {s : Scale} {σ : Type}

namespace Brief
variable {A : Soup s} (b : A.Brief) [s.Ample]

def outputs := b.entries.out ∪ lowBits 2 A.weight ∪ lowBits (shortWidth s + 2) A.exp ∪ b.label.ofFn A.key

lemma row_emit : Makes (smallArity s) b.row.src (s.B 200000) b.outputs := by
  refine ((((b.entries.compute b.zero b.coord_len).union (b.wt_bits.low 2)).union
    (b.exp_bits.low (shortWidth s+2))).union b.key_bits.make).mono ?_
  have t := b.key_len
  unfold shortWidth bitBudget at *
  polycost s

def count := s.B 952000 + s.B 200000 + s.B 120000

structure Budget : Prop where
  width : shortWidth s + 2 ≤ s.B 300000
  test : b.row.Fast (smallArity s) (s.B 952000)
  inside : Makes (smallArity s) b.row.src (s.B 200000) b.outputs
  outside : Makes (smallArity s) (inputCodec s).src (s.B 120000) b.inputs.out
  total : count (s:=s) ≤ s.B 2000000

lemma budget : b.Budget := by
  exact ⟨by polycost s,b.row_fast,b.row_emit,b.inputs.compute b.zero b.coord_len,
    by unfold count; polycost s⟩
end Brief

end SumProductProof.Soup

end

