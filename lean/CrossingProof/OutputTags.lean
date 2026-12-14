import CrossingProof.SmallOutputs

/- Chapter 8. §8.7. Inject an optional destination into either component of a disjoint union. Inactive fields have the canonical all-zero representation. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

variable {D' : Signals X} {w k : ℕ} {a : X → Option C} {b : X → Option D}

lemma left_tag (h : c.option.Easy w D' k a) :
    (c.sum d).option.Easy w D' k (fun r => (a r).map Sum.inl) := by
  rintro (_|((_ | i) | j))
  · exact h.isSome.congr (fun r => by dsimp only; cases a r <;> rfl)
  · exact h.isSome.congr (fun r => by dsimp only; cases a r <;> rfl)
  · exact (h (.inr i)).congr (fun r => by dsimp only; cases a r <;> rfl)
  exact (Bit.const false).congr (fun r => by dsimp only; cases j <;> cases a r <;> rfl)

lemma right_tag (h : d.option.Easy w D' k b) :
    (c.sum d).option.Easy w D' k (fun r => (b r).map Sum.inr) := by
  rintro (_|(j | (_ | i)))
  · exact h.isSome.congr (fun r => by dsimp only; cases b r <;> rfl)
  · exact (Bit.const false).congr (fun r => by dsimp only; cases j <;> cases b r <;> rfl)
  · exact h.isSome.congr (fun r => by dsimp only; cases b r <;> rfl)
  exact (h (.inr i)).congr (fun r => by dsimp only; cases b r <;> rfl)

lemma give_left (u : Option C) (z : ℤ) :
    give (u.map (Sum.inl (β:=D))) z = Sum.elim (give u z) 0 := by
  funext t
  cases u <;> cases t <;> simp [give,postAt]

lemma give_right (u : Option D) (z : ℤ) :
    give (u.map (Sum.inr (α:=C))) z = Sum.elim (0 : C → ℤ) (give u z) := by
  funext t
  cases u <;> cases t <;> simp [give,postAt]

end SumProductProof.Second

end

