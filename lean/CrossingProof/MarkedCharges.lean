import CrossingProof.OppositeUnits
import CrossingProof.RootLedger

/- Chapter 8. §8.6. One copy of the two opposite charges at the root cancels the external pair exactly when the address and bit have the correct joint multiplicity. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

variable {s : Scale} {X : Type}
abbrev InputMark (s : Scale) := Bool × (s.pid × Bool)
def ticket (a : s.pid × Bool) : InputMark s → ℤ := pairCharge (true,a) (false,a)

lemma ticket_total (m : Multiset (s.pid × Bool)) (a : s.pid × Bool) (b : Bool) :
    (m.map ticket).sum (b,a) = if b then (m.count a : ℤ) else -(m.count a : ℤ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,ih,Multiset.count_cons]
    cases b <;> by_cases e : a = u <;> simp [ticket,pairCharge,postAt,e,add_comm]

lemma compare_tickets (m n : Multiset (s.pid × Bool)) :
    (∀ a, (m.map ticket).sum a - (n.map ticket).sum a ≤ 0) ↔ m = n := by
  constructor
  · intro h
    apply Multiset.ext.mpr
    intro a
    have u := h (true,a)
    have v := h (false,a)
    rw [ticket_total,ticket_total] at u v
    simp only [↓reduceIte,Bool.false_eq_true] at u v
    omega
  rintro rfl a
  exact sub_nonpos.mpr le_rfl

namespace Library
variable (B : Library s)

def markCharge (r : B.Row) : InputMark s → ℤ := if B.first r.2 then ticket (B.identity r) else 0

lemma sum_marks (m : Multiset B.Row) :
    (m.map B.markCharge).sum = ((B.marked m).map ticket).sum := by
  unfold markCharge marked roots
  rw [sum_pick,Multiset.map_map]
  rfl

lemma external (x : s.Input) (a : InputMark s) :
    ∑ p, (-ticket (s:=s) (p,x p)) a = -((markAll x).map ticket).sum a := by
  rw [markAll,Multiset.map_tab,Multiset.sum_tab,Finset.sum_apply]
  simp [Finset.sum_neg_distrib]
end Library

end SumProductProof.First

end

