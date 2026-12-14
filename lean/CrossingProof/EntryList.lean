import CrossingProof.GroupedSoup

/- Chapter 8. §8.6. The output indices are two directions for the input check, one slot per additive test, and two directions on each of the four ports. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
open Classical
namespace SumProductProof.First.Annotation

variable {s : Scale} {B : Library s} {x : s.Input} {M R K : ℕ}
  (P : Annotation B M R K) 

abbrev Entries (B : Library s) := Bool ⊕ (B.D ⊕ (Port × Bool))

def unitSign (b : Bool) : ℤ := if b then 1 else -1

def whereTo (r : P.Row) : Entries B → P.Coord :=
  Sum.elim (fun b => .inl (b,B.identity (P.plain r)))
    (Sum.elim (fun d => .inr (.inl d)) (fun i => .inr (.inr
      (if i.2 then P.wire r i.1 else (P.wire r i.1).swap))))

def howMuch (r : P.Row) : Entries B → ℤ :=
  Sum.elim (fun b => if B.first (P.plain r).2 then unitSign b else 0)
    (Sum.elim (B.delta (P.plain r)) (fun i => unitSign i.2))

def external (a : s.pid × Bool) (b : Bool) : P.Coord := .inl (b,a)

lemma outside_list (a : s.pid × Bool) :
    P.outside a.1 a.2 = ∑ b, postAt (P.external a b) (-unitSign b) := by
  funext j
  rw [Fintype.sum_bool]
  cases j with
  | inl j =>
    simp [outside,ticket,pairCharge,external,unitSign,postAt]
    split_ifs <;> norm_num
  | inr j =>
    simp [outside,external,postAt]

lemma inside_list [Fintype B.D] (r : P.Row) :
    P.charge r = ∑ i, postAt (P.whereTo r i) (P.howMuch r i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_sum_type,Fintype.sum_prod_type]
  funext j
  rcases j with j | (j | j)
  · by_cases e : B.first (P.plain r).2 <;>
      simp [charge,Library.markCharge,e,ticket,pairCharge,whereTo,howMuch,unitSign,
        Finset.sum_apply,postAt]
    split_ifs <;> rfl
  · simp [charge,whereTo,howMuch,Finset.sum_apply,postAt]
  · simp [charge,whereTo,howMuch,portCharge,pairCharge,unitSign,
      Finset.sum_apply,postAt]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs <;> rfl

end SumProductProof.First.Annotation

end

