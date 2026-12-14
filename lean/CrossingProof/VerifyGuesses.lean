import CrossingProof.ComparePackets
import CrossingProof.PacketOrder
import CrossingProof.HeaderTests
import CrossingProof.GuessSize

/- Chapter 8. §8.7. Combine sorting, nonemptiness and common key with the canonical packet list, count, exponent and all sparse equalities. Restriction to passing guesses adds no witnesses. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


variable [s.Ample]
lemma pass_test (m : Len s) :
    Test (smallArity s) (B.guessCode m).src (s.B (10^19)) B.pass := by
  have g := Easy.id (w:=smallArity s) (k:=0) (B.guessCode m)
  have a := g.snd
  have b := g.fst
  have r := (B.count_test a b).and ((B.exponent_test a b).and (B.total_test a b))
  have h := (B.nonempty_test a).and ((B.pure_test a b.fst.fst).and ((B.order_test b).and r))
  exact ((B.sorted_test a).and h).mono (by polycost s)

lemma witness_fast (m : Len s) : (B.witnessCode m).Fast (smallArity s) (s.B (10^20)) := by
  refine ((B.fast_guess m).restrict ((B.pass_test m).congr ?_)).mono (by polycost s)
  intro t
  exact ⟨fun h => ⟨⟨t,h⟩,rfl⟩,by rintro ⟨u,rfl⟩; exact u.property⟩

omit [s.Ample] in
lemma label_easy (m : Len s) :
    (word _).Easy (smallArity s) (B.witnessCode m).src 0 B.label :=
  fun i => ((Easy.id (w:=smallArity s) (k:=0) (B.witnessCode m)).val.fst)
    ((B.fieldCode m).pos.symm i)

end SumProductProof.Second.Book

end

