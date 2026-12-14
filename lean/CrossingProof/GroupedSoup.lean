import CrossingProof.BalancedBag
import CrossingProof.MarkedCharges

/- Chapter 8. §8.6. The signed multiset description uses three disjoint groups of coordinates. The cap and the two-sided exponent test are unchanged by annotation. -/
set_option autoImplicit false
set_option maxHeartbeats 1660000
noncomputable section
open Classical
namespace SumProductProof.First.Annotation

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : Annotation B M R K) 

abbrev ColorPair := Socket (Dart P.Color)
abbrev Coord := InputMark s ⊕ (B.D ⊕ P.ColorPair)

def charge (r : P.Row) : P.Coord → ℤ := Sum.elim (B.markCharge (P.plain r))
    (Sum.elim (B.delta (P.plain r)) (portCharge P.wire r))

def outside (p : s.pid) (b : Bool) : P.Coord → ℤ := Sum.elim (-ticket (p,b)) 0

abbrev soup : Soup s where
  Row := P.Row
  Coord := P.Coord
  Key := Fin M
  charge := P.charge
  extCharge := P.outside
  threshold _ := false
  exp := B.power ∘ P.plain
  weight r := B.L.wt (P.plain r).2
  weight_bound _ := B.L.cheap _
  cap := capacity s
  key := P.key

lemma sum_input (m : Multiset P.Row) (a : InputMark s) :
    P.soup.charges m (.inl a) = ((B.marked (P.erase m)).map ticket).sum a := by
  rw [← B.sum_marks,erase,Multiset.map_map,Soup.charges,Pi.multiset_sum_apply,
    Pi.multiset_sum_apply,Multiset.map_map,Multiset.map_map]
  rfl

lemma sum_delta (m : Multiset P.Row) (d : B.D) :
    P.soup.charges m (.inr (.inl d)) = B.aggregate (P.erase m) d := by
  rw [Library.aggregate,erase,Multiset.map_map,Soup.charges,Pi.multiset_sum_apply,
    Pi.multiset_sum_apply,Multiset.map_map,Multiset.map_map]
  rfl

lemma sum_port (m : Multiset P.Row) (a : P.ColorPair) :
    P.soup.charges m (.inr (.inr a)) = (m.map (portCharge P.wire)).sum a := by
  rw [Soup.charges,Pi.multiset_sum_apply,Pi.multiset_sum_apply,Multiset.map_map,Multiset.map_map]
  rfl

lemma exp_eq (m : Multiset P.Row) :
    P.soup.exponent m = B.exponent (P.erase m) := by
  rw [Library.exponent,erase,Multiset.map_map]
  rfl

lemma term_eq (m : Multiset P.Row) : P.soup.term m = B.term (P.erase m) := by
  rw [Soup.term,Library.term,P.exp_eq,Soup.weights,erase,Multiset.map_map]
  rfl

end SumProductProof.First.Annotation

end

