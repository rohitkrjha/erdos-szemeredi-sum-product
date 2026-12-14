import CrossingProof.ActualProfile

/- Chapter 8. §8.7. One valid multiset for each accepted profile and each tuple of grouped choices, and conversely. A formally accepted profile with no realizations has an empty fiber. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


abbrev Family (x : s.Input) := Σ p : B.Selected x, p.val.Choices

variable {x : s.Input}
def assemble (z : B.Family x) : B.A.Config x :=
  ⟨z.1.val.gather z.2,(z.1.val.allowed_iff z.2 x).mp z.1.property⟩

variable [s.Ample]
lemma bijective (x : s.Input) : Function.Bijective (B.assemble (x:=x)) := by
  constructor
  · rintro ⟨p,u⟩ ⟨q,v⟩ h
    have e : p.val.gather u = q.val.gather v := congrArg Subtype.val h
    have same : p = q := Subtype.ext ((B.actual_gather _ u).symm.trans
      ((congrArg B.actual e).trans (B.actual_gather _ v)))
    subst q
    have eq : u = v := by
      funext i
      apply Subtype.ext
      rw [← p.val.recover u i,e,p.val.recover]
    rw [eq]
  intro g
  have a := B.ungroup g.val g.property
  have b := ((B.actual g.val).allowed_iff (B.selected g.val) x).mpr (by rw [a]; exact g.property)
  exact ⟨⟨⟨_,b⟩,B.selected g.val⟩,Subtype.ext a⟩

end SumProductProof.Second.Book

end

