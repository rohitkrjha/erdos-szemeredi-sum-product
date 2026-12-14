import CrossingProof.SummarySizes
import CrossingProof.SupportUnion

/- Chapter 8. §8.7. Each row has at most as many supported coordinates as actual postings. Induction adds these bounds over a multiset, and the same count controls the maximum absolute sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


lemma row_support (r : B.A.Row) : supportSize (B.A.charge r) ≤ shortWidth s := by
  rw [B.fmt.entries.spec]
  apply le_trans (supportSize_sum ..)
  refine (Finset.sum_le_card_nsmul _ _ 1 (fun _ _ => supportSize_unit ..)).trans ?_
  simpa [Nat.card_eq_fintype_card] using B.fmt.entries.count

lemma list_support (g : Multiset B.A.Row) :
    supportSize (B.A.charges g) ≤ g.card * shortWidth s := by
  induction g using Multiset.induction_on with
  | empty => simp [Soup.charges]
  | cons r g ih =>
    rw [Soup.charges,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,add_mul,
      one_mul,add_comm (g.card * _)]
    exact (supportSize_add ..).trans (Nat.add_le_add (B.row_support r) ih)

lemma row_abs (r : B.A.Row) (c : B.A.Coord) :
    (B.A.charge r c).natAbs ≤ shortWidth s * height s := by
  rw [B.fmt.entries.spec,Finset.sum_apply]
  apply le_trans (Int.natAbs_sum_le ..)
  refine (Finset.sum_le_card_nsmul _ _ (height s) ?_).trans ?_
  · intro i _
    unfold postAt
    split
    · exact B.fmt.entries.small i r
    · exact Nat.zero_le _
  rw [Finset.card_univ,← Nat.card_eq_fintype_card,smul_eq_mul]
  exact Nat.mul_le_mul_right _ B.fmt.entries.count

variable [s.Ample]
lemma group_abs {g : Multiset B.A.Row} (h : g.card ≤ groupCap s) :
    (B.A.exponent g).natAbs ≤ 2^(width s) ∧
    ∀ c, (B.A.charges g c).natAbs ≤ 2^(width s) := by
  have z (g : Multiset B.A.Row) :
      (B.A.exponent g).natAbs ≤ g.card * height s ∧
        ∀ c, (B.A.charges g c).natAbs ≤ g.card * (shortWidth s * height s) := by
    induction g using Multiset.induction_on with
    | empty => simp [Soup.exponent,Soup.charges]
    | cons r g ih =>
      rw [Multiset.card_cons,Nat.succ_mul,Nat.succ_mul]
      constructor
      · rw [Soup.exponent,Multiset.map_cons,Multiset.sum_cons,add_comm]
        exact (Int.natAbs_add_le ..).trans (Nat.add_le_add ih.1 (B.fmt.exp_small r))
      intro c
      rw [Soup.charges,Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,add_comm]
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (ih.2 c) (B.row_abs r c))
  refine ⟨(z g).1.trans ((Nat.mul_le_mul_right _ (h.trans (one_field s))).trans (amount_room s)),?_⟩
  intro c
  refine (z g).2 c |>.trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ h).trans
    (capacity_slots s))).trans (amount_room s)

end SumProductProof.Second.Book

end

