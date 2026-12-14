import CrossingProof.Columns

/- Chapter 8. §8.7. Two opposite postings at tagged coordinates impose equality of multisets, without assuming distinct messages. This handles requests, roots and exposed bits by the same calculation. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
namespace SumProductProof.Second.Columns

open Multiset
variable {s : Scale} {R C E : Type}

def twin (c : C) := First.pairCharge (true,c) (false,c)
abbrev send (C : Type) := Slots.total (twin (C:=C))

lemma multiplicity [DecidableEq C] (m : Multiset C) (c : C) (b : Bool) :
    send C m (b,c) = if b then (m.count c : ℤ) else -(m.count c : ℤ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons u m ih =>
    rw [send,Slots.total_apply,map_cons,sum_cons,Pi.add_apply,count_cons]
    change twin u _ + send C m _ = _
    rw [ih]
    cases b <;> by_cases h : c = u <;>
      simp [twin,First.pairCharge,postAt,h,add_comm]

lemma same (m n : Multiset C) :
    (∀ t, (send C m - send C n) t ≤ 0) ↔ m = n := by
  constructor
  · intro a
    apply Multiset.ext.mpr
    intro c
    have b := a (true,c)
    have d := a (false,c)
    simp only [Pi.sub_apply,multiplicity,ite_true,Bool.false_eq_true,ite_false] at b d
    omega
  rintro rfl t
  simp

def equal (s : Scale) (f g : R → Multiset C) : Columns s R (Bool × C) :=
  plain s (fun r => send C (f r) - send C (g r))

lemma equal_iff (f g : R → Multiset C) (m : Multiset R) (x : s.Input) :
    (equal s f g).holds m x ↔ Slots.total f m = Slots.total g m := by
  rw [equal,plain_iff,← same]
  have tot (a : R → Multiset C) : send C (Slots.total a m) = (m.map (fun r => send C (a r))).sum := by
    rw [Slots.total_apply a m,map_multiset_sum,Multiset.map_map]
    rfl
  rw [tot,tot]
  simp only [sub_eq_add_neg,sum_map_add,sum_map_neg]

end SumProductProof.Second.Columns

end

