import CrossingProof.BranchLists

/- Chapter 8. §8.7. Select the weight or exponent on a disjoint union of row alphabets, using the two presence bits and the corresponding optional decoders. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

lemma choose_digits {f : X → ℤ} {g : Y → ℤ} {a b : ℕ}
    (h : Digits (fan s) x.src a f) (k : Digits (fan s) y.src b g) :
    Digits (fan s) (x.sum y).src (0+(a+1)+(b+1)+1) (Sum.elim f g) := by
  have p := Easy.id (w:=fan s) (k:=0) (x.sum y)
  refine (Digits.ite p.isLeft.test (optional_digits h p.getLeft? 0)
    (optional_digits k p.getRight? 0)).congr ?_
  intro r
  cases r <;> rfl

end SumProductProof.Second

end

