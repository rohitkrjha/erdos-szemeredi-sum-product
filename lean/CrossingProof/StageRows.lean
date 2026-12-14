import CrossingProof.Columns

/- Chapter 8. §8.7. The row alphabet is a tagged union of headers, packets and stamped compressed records. The multiset has a unique decomposition into these three components. -/
set_option autoImplicit false
set_option maxHeartbeats 1760000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)


abbrev Row := B.Page ⊕ S.Tile
def rows (h : Multiset B.Mark) (l : Multiset B.Line) (t : Multiset S.Tile) : Multiset S.Row :=
  ((h.map Sum.inl + l.map Sum.inr).map Sum.inl) + t.map Sum.inr

lemma split_two {A C : Type} (m : Multiset (A ⊕ C)) :
    ∃ h : Multiset A, ∃ l : Multiset C, m = h.map Sum.inl + l.map Sum.inr := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0,0,rfl⟩
  | cons a m ih =>
    obtain ⟨h,l,rfl⟩ := ih
    cases a with
    | inl a => exact ⟨a ::ₘ h,l,by rw [map_cons,cons_add]⟩
    | inr a => exact ⟨h,a ::ₘ l,by rw [map_cons,add_cons]⟩

lemma split_three (m : Multiset S.Row) :
    ∃ h l t, m = S.rows h l t := by
  obtain ⟨q,t,rfl⟩ := split_two m
  obtain ⟨h,l,rfl⟩ := split_two q
  exact ⟨h,l,t,rfl⟩

lemma unique_two {A C : Type} {h g : Multiset A} {l t : Multiset C}
    (e : h.map Sum.inl + l.map Sum.inr = g.map Sum.inl + t.map Sum.inr) : h = g ∧ l = t := by
  have gone {X Y : Type} (v : Multiset X) : v.filterMap (fun _ => (none : Option Y)) = 0 := by
    induction v using Multiset.induction_on with
    | empty => rfl
    | cons x v ih => simpa using ih
  have a := congrArg (filterMap (@Sum.getLeft? A C)) e
  have b := congrArg (filterMap (@Sum.getRight? A C)) e
  simp [filterMap_map,Function.comp_def,gone] at a b
  exact ⟨a,b⟩

def mux {Y : Type} (f : B.Mark → Y) (g : B.Line → Y) (d : S.Tile → Y) : S.Row → Y :=
  Sum.elim (Sum.elim f g) d

lemma row_sum {Y : Type} [AddCommMonoid Y] (f : B.Mark → Y) (g : B.Line → Y)
    (d : S.Tile → Y) (h l t) :
    ((S.rows h l t).map (S.mux f g d)).sum =
    (h.map f).sum + (l.map g).sum + (t.map d).sum := by
  rw [rows,map_add,map_map,map_map,map_add,map_map,map_map,sum_add,sum_add]
  rfl

end SumProductProof.Second.Stage

end

