import CrossingProof.BlockChoices
import CrossingProof.SignedTotals

/- Chapter 8. §8.7. All guesses with the indicated bits are in bijection with the corresponding multisets. Weights can vanish, so surjectivity is proved even for zero terms. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


variable (k : B.A.Key) (j : B.Job)
def count := ∑ᶠ g : B.Choice k j, B.A.weights g.val

lemma from_guess (u : B.Witness j.1) (e : B.label u = B.wordAt (B.field k j)) :
    u ∈ Set.range (B.realize (k:=k) (j:=j)) := by
  have f : u.val.1 = B.field k j := B.word_inj e
  have hu := u.property.2
  rw [f,B.job_field] at hu
  let g : B.Choice k j := ⟨Slots.contents u.val.2,hu⟩
  refine ⟨g,Subtype.ext (Prod.ext f.symm ?_)⟩
  exact B.guess_unique (B.placed_ok g).1 u.property.1 (B.placed_ok g).2

lemma count_eq : (∑ᶠ u : B.Witness j.1, if B.label u = B.wordAt (B.field k j)
    then B.weight u else 0) = B.count k j := by
  refine sum_on_support B.realize B.realize_inj ?_ ?_
  · intro g
    rw [ite_eq_left (show B.label (B.realize g) = B.wordAt (B.field k j) from rfl)]
    exact congrArg B.A.weights (B.placed_ok g).2
  intro u h
  apply B.from_guess k j u
  by_contra e
  exact h (ite_eq_right e)

end SumProductProof.Second.Book

end

