import CrossingProof.GuessData
import CrossingProof.OptionalEntry

/- Chapter 8. §8.7. Check every pair of slots in decreasing binary order and every occupied slot against its proposed key. This also works for an empty row alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable {σ : Type} {D : Signals σ} {v : σ → B.Pad} {m : Len s} {f : σ → B.Field m}
variable [s.Ample]

lemma sorted_test (a : B.padCode.Easy (smallArity s) D 0 v) :
    Test (smallArity s) D (s.B (10^16)) (fun t => B.sorted (v t)) := by
  have r (i j : Index s) :=
    (Test.const (k:=0) (i ≤ j)).imp ((a.apply j).order_le (a.apply i))
  refine ((Test.all (fun i => Test.all (r i))).congr ?_).mono ?_
  · intro t
    exact ⟨fun h _ _ e => h _ _ e,fun h _ _ e => h e⟩
  rw [Nat.card_fin,len_option]
  have u := B.fmt.row_len
  unfold shortWidth at u
  unfold groupCap
  polycost s

lemma pure_test {k : σ → B.A.Key}
    (a : B.padCode.Easy (smallArity s) D 0 v)
    (h : B.fmt.label.Easy (smallArity s) D 0 k) :
    Test (smallArity s) D (s.B (10^16)) (fun t => B.pure (k t) (Slots.contents (v t))) := by
  have r (i : Index s) := (a.apply i).isSome.test.imp
    ((optional_field B.fmt.key_bits.some (a.apply i) none).eq h.some)
  refine ((Test.all r).congr ?_).mono ?_
  · intro t
    constructor
    · intro b x hx
      obtain ⟨i,e⟩ := Slots.mem_contents.mp hx
      simpa [e] using b i (by simp [e])
    intro b i _
    have g : ∀ x, v t i = some x → B.A.key x = k t :=
      fun x e => b x (Slots.mem_contents.mpr ⟨i,e⟩)
    rename_i p
    cases e : v t i with
    | none => simp [e] at p
    | some x => exact congrArg some (g x e)
  rw [Nat.card_fin,len_option]
  have u := B.fmt.key_len
  unfold shortWidth at u
  unfold groupCap bitBudget
  polycost s

end SumProductProof.Second.Book

end

