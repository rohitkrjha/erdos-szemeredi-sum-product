import CrossingProof.GroupProduct
import CrossingProof.GroupCount
import CrossingProof.VerifyGuesses

/- Chapter 8. §8.7. The panel family is uniform over all allowed packet counts. The construction even gives width max(4,ℓ^(1/25))+6 and returns zero on words that are not summary encodings. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


abbrev cutoff : ℕ := 10^22
abbrev sizeBound : ℕ := 10^24
abbrev Panels := ∀ m : Len s, Slab (B.terminals m)

def correct (P : B.Panels) := ∀ (k : B.A.Key) (j : B.Job),
  (P j.1).value (B.wordAt (B.field k j)) = B.count k j

variable [s.Ample]

lemma gate_room (s : Scale) [s.Ample] :
    max 4 (smallArity s) + 6 ≤ s.B 500 := by
  have e : 4 ≤ smallArity s := by polycost s
  rw [max_eq_right e]
  unfold smallArity
  polycost s

lemma build_panel (m : Len s) :
    ∃ P : Slab (B.terminals m), P.Small (s.B sizeBound) (s.B 500) ∧
      ∀ x, P.value x = ∑ᶠ u : B.Witness m, if B.label u = x then B.weight u else 0 := by
  obtain ⟨P,hp,val⟩ := First.circuit_panel (M:=s.B cutoff) (B.witness_fast m)
    (B.label_easy m) (B.weight_digits m) B.product_le
    (by rw [Nat.mul_zero,Nat.zero_add]; polycost s)
    ((B.terminal_limit m).trans (s.B_mono (by decide)))
  exact ⟨P,hp.mono (by polycost s) (gate_room s),val⟩

lemma panels : ∃ P : B.Panels, (∀ m, (P m).Small (s.B sizeBound) (s.B 500)) ∧ B.correct P := by
  choose P b v using B.build_panel
  exact ⟨P,b,fun k j => (v _ _).trans (B.count_eq k j)⟩

end SumProductProof.Second.Book

end

