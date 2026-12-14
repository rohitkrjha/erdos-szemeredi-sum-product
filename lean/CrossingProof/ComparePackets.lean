import CrossingProof.RecordList
import CrossingProof.MatchNet

/- Chapter 8. §8.7. This equality test compares the net charge of all guessed records with the proposed sparse vector. It is independent of any prior sorting test. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable {σ : Type} {D : Signals σ} {v : σ → B.Pad} {m : Len s} {f : σ → B.Field m}
variable [s.Ample]

lemma records (a : B.padCode.Easy (smallArity s) D 0 v) :
    Visible s B.fmt.coord D (B.location ∘ v) (B.value ∘ v) := by
  refine ⟨B.record_count,?_,?_,?_⟩
  · intro i
    exact (optional_field (B.fmt.entries.slot i.2) (a.apply i.1) _).mono (by
      unfold bitBudget
      polycost s)
  · intro i
    exact (optional_digits (B.fmt.entries.bits i.2) (a.apply i.1) 0).mono (by
      unfold bitBudget
      polycost s)
  intro t i
  simp only [Function.comp_apply,value]
  cases v t i.1 with
  | none => exact Nat.zero_le _
  | some r =>
    exact (B.fmt.entries.small i.2 r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))

omit [s.Ample] in
lemma packets (b : (B.fieldCode m).Easy (smallArity s) D 0 f) :
    Visible s B.fmt.coord D (fun t i => ((f t).2 i).1)
      (fun t i => ((f t).2 i).2.val) :=
  ⟨by rw [Nat.card_fin]; exact Nat.le_of_lt_succ m.isLt,
    fun i => (b.snd.apply i).fst.mono (Nat.zero_le _),
    fun i => (b.snd.apply i).snd.signed_val.mono (Nat.zero_le _),fun t i => ((f t).2 i).2.property⟩

lemma total_test (a : B.padCode.Easy (smallArity s) D 0 v)
    (b : (B.fieldCode m).Easy (smallArity s) D 0 f) :
    Test (smallArity s) D (s.B (10^18))
      (fun t => read (f t).2 = B.A.charges (Slots.contents (v t))) := by
  refine ((B.packets b).compare (B.records a) B.fmt.coord_len).congr ?_
  intro t
  rw [← B.record_total]
  rfl

end SumProductProof.Second.Book

end

