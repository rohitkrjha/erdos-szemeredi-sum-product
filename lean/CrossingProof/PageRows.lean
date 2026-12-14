import CrossingProof.FamilySum

/- Chapter 8. §8.7. A profile consists of one header per key plus its packet rows. The packet ordinal is a bounded index, so it and its declared length have a unique encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


abbrev Pos (s : Scale) := Σ m : Len s, Fin m.val
abbrev Stamp := B.A.Key × Len s
abbrev Mark := B.Stamp × Core s
abbrev Line := (B.A.Key × Pos s) × B.Block
abbrev Page := B.Mark ⊕ B.Line

def mark (k : B.A.Key) (j : B.Job) : B.Mark := ((k,j.1),j.2.1)
def line (k : B.A.Key) (j : B.Job) (i : Fin j.1.val) : B.Line :=
  ((k,⟨j.1,i⟩),j.2.2 i)

namespace Profile
variable {B} (p : B.Profile)
def pages : Multiset B.Page := ∑ i : p.Used,
  (({Sum.inl (B.mark (p.key i) (p.item i))} : Multiset B.Page) +
    Multiset.tab (fun t => (Sum.inr (B.line (p.key i) (p.item i) t) : B.Page)))
lemma pages_card : p.pages.card = p.volume := by
  rw [pages,Multiset.card_sum,volume]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Multiset.card_add,Multiset.card_singleton,Multiset.card_tab,Nat.card_fin]
end Profile

end SumProductProof.Second.Book

end

