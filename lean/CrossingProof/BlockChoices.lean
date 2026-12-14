import CrossingProof.GuessData

/- Chapter 8. §8.7. A choice is a multiset, with no ordering or padding data. Its canonical sorted realization is an injection into accepted panel guesses. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


abbrev Choice (k : B.A.Key) (j : B.Job) := {g // B.describes k j g}
variable {k : B.A.Key} {j : B.Job}

lemma choice_bound (g : B.Choice k j) : g.val.card ≤ groupCap s :=
  g.property.2.2.2.1.ge.trans (Nat.le_of_lt_succ j.2.1.1.isLt)

def placed (g : B.Choice k j) := (B.guess_of g.val (B.choice_bound g)).choose

lemma placed_ok (g : B.Choice k j) : B.sorted (B.placed g) ∧ Slots.contents (B.placed g) = g.val :=
  (B.guess_of g.val (B.choice_bound g)).choose_spec

def realize (g : B.Choice k j) : B.Witness j.1 :=
  ⟨(B.field k j,B.placed g),⟨(B.placed_ok g).1,by
    change B.describes k (B.job (B.field k j)) (Slots.contents (B.placed g))
    rw [B.job_field,(B.placed_ok g).2]
    exact g.property⟩⟩

lemma realize_inj : Function.Injective (B.realize (k:=k) (j:=j)) := by
  intro a b e
  have h : B.placed a = B.placed b := congrArg (fun t => t.val.2) e
  exact Subtype.ext ((B.placed_ok a).2.symm.trans
    ((congrArg Slots.contents h).trans (B.placed_ok b).2))

instance finiteChoice : Finite (B.Choice k j) :=
  Finite.of_injective _ B.realize_inj

end SumProductProof.Second.Book

end

