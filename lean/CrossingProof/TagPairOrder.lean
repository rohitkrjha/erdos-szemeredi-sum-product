import CrossingProof.KeyLookup

/- Chapter 8. §8.7. Reassociate a composite message after attaching its key. This is a permutation of bits, including all inactive fields. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

variable {E : Type} {e : Codec E}

lemma key_triple {v : X → C} {u : X → Option (D × E)} (h : c.Easy (fan s) x.src 0 v)
    (g : (d.prod e).option.Easy (fan s) x.src 1 u) :
    ((c.prod d).prod e).option.Easy (fan s) x.src (fee s 0)
      (fun r => (u r).map fun p => ((v r,p.1),p.2)) := by
  have a := key_pair h g
  rintro (_|((i|i)|i))
  · exact a.isSome.congr (fun r => by dsimp only; cases u r <;> rfl)
  · exact (a (.inr (.inl i))).congr (fun r => by dsimp only; cases u r <;> rfl)
  · exact (a (.inr (.inr (.inl i)))).congr (fun r => by dsimp only; cases u r <;> rfl)
  exact (a (.inr (.inr (.inr i)))).congr (fun r => by dsimp only; cases u r <;> rfl)

end SumProductProof.Second

end

