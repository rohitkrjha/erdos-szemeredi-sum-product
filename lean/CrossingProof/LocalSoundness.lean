import CrossingProof.GroupedSoup

/- Chapter 8. §8.6. Both orientations of every equality are tested. Thus the global inequalities, exponent and cap give exactly the original conditions on the annotated multiset. -/
set_option autoImplicit false
set_option maxHeartbeats 1660000
noncomputable section
open Classical
namespace SumProductProof.First.Annotation

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : Annotation B M R K) 

lemma checks (m : Multiset P.Row) (x : s.Input) :
    (∀ c : P.Coord, P.soup.charges m c + ∑ p, P.outside p (x p) c ≤ 0) ↔
      B.marked (P.erase m) = Library.markAll x ∧
      (∀ d, B.aggregate (P.erase m) d ≤ 0) ∧ Bal P.wire m := by
  rw [← compare_tickets,← ports_iff]
  have a (v) : P.soup.charges m (.inl v) + ∑ p, P.outside p (x p) (.inl v) =
      ((B.marked (P.erase m)).map ticket).sum v - ((Library.markAll x).map ticket).sum v := by
    rw [P.sum_input,sub_eq_add_neg,← Library.external]
    rfl
  have b (v : B.D ⊕ P.ColorPair) :
      ∑ p, P.outside p (x p) (.inr v) = 0 :=
    Finset.sum_eq_zero fun _ _ => rfl
  simp only [Sum.forall,a,b,add_zero,P.sum_delta,P.sum_port]

lemma correct (x : s.Input) (m : Multiset P.Row) :
    P.soup.Valid x m ↔ P.Sound x m := by
  have card : (P.erase m).card = m.card := Multiset.card_map ..
  constructor
  · intro h
    obtain ⟨mark,gate,bal⟩ := (P.checks m x).mp (by exact h.charges)
    exact ⟨bal,mark,gate,card.le.trans h.size,h.lo.trans_eq (P.exp_eq m),
      (P.exp_eq m).symm.trans_le h.hi⟩
  rintro ⟨h,c⟩
  exact ⟨card.symm.le.trans c.cap,c.lo.trans_eq (P.exp_eq m).symm,(P.exp_eq m).trans_le c.hi,
    (P.checks m x).mpr ⟨c.marks,c.gate,h⟩⟩

end SumProductProof.First.Annotation

end

