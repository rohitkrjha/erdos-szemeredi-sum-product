import CrossingProof.AllPostings

/- Chapter 8. §8.5. Separate the combined ledger into independent sums over the three kinds of addresses. A source record is counted once even if many seats request the same bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

variable (x : s.Input) (i : s.Pin) (v : Plans s)

lemma balance_box (b : Box s) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance,cargo,sum_letters,Fintype.sum_sum_type]
  simp [give,post,charge,postAt,notesAmt,-Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

lemma balance_special (j : Fin 3) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance,cargo,sum_letters,Fintype.sum_sum_type]
  simp [give,post,charge,postAt]

abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)
def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2
def hits (q : s.pid) := Finset.univ.filter (fun r => q = req x i v r)

omit [s.Ample] in
lemma credit_sum (q : s.pid) :
    ∑ p, charge (give (header x i p)) (.inr (.inr q)) =
      if x q then -((2^span s : ℕ) : ℤ) else 0 := by
  rw [Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · simp [give,header,charge,postAt]
    split_ifs with e <;> simp [e,credit,Sim.zeroAmt]
  intro p _ e
  simp [give,header,charge,postAt,Ne.symm e]

lemma balance_pid (q : s.pid) : balance x i v (.inr (.inr q)) =
    (if x q then -((2^span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance,cargo,sum_letters]
  rw [Finset.sum_add_distrib,credit_sum]
  congr 1
  rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp,
    hits,Finset.sum_filter]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,post,charge,postAt,Sim.oneAmt,req,
    reduceCtorEq,ite_false,Sum.inr.injEq,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact if_congr Iff.rfl rfl rfl

lemma hits_bound (q : s.pid) : (hits x i v q).card ≤ 2^span s := by
  refine (hits x i v q).card_le_univ.trans ?_
  rw [Fintype.card_prod,Fintype.card_prod,s.pid_card,Fintype.card_fin]
  simpa only [Nat.card_eq_fintype_card] using reads_bound s

end SumProductProof.Host

end

