import CrossingProof.ProfileCount

/- Chapter 8. §8.7. Set the second replacement budget Z=Nℓ^(P−G+100). The terminal sum fits Z. The profile count leaves two further bits for the global quarter-unit error. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


abbrev degree : ℕ := peak-gap+1000000
abbrev sizeCap (s : Scale) := s.N * s.B (peak - 10000*10000)

lemma allocation (s : Scale) : allowance s * s.B 400000 ≤ s.N*s.B degree := by
  rw [allowance,mul_assoc,← s.B_add]
  exact Nat.mul_le_mul_left _ (s.B_mono (by decide))

lemma error_room (s : Scale) :
    allowance s * s.B 450000 + 2 ≤ s.N*s.B degree*s.B 1 := by
  have h : allowance s * s.B 450000 ≤ s.N*s.B degree := by
    rw [allowance,mul_assoc,← s.B_add]
    exact Nat.mul_le_mul_left _ (s.B_mono (by decide))
  have t : 2 ≤ s.N*s.B degree := s.two_B.trans
    ((s.B_mono (by decide : 1 ≤ degree)).trans (Nat.le_mul_of_pos_left _ s.N_pos))
  exact (Nat.add_le_add h t).trans ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ s.two_B))

lemma size_room (s : Scale) : allowance s + s.N*s.B degree*s.B 1 ≤ sizeCap s := by
  rw [allowance,mul_assoc,← s.B_add,← mul_add]
  refine Nat.mul_le_mul_left _ ?_
  exact (Scale.Bsum (s:=s) (i:=peak-gap) (j:=degree+1) le_rfl le_rfl).trans
    (s.B_mono (by decide))

variable [s.Ample]
lemma ports {x : s.Input} (p : B.Selected x) :
    ∑ i, B.terminals (p.val.len i) ≤ s.N*s.B degree := by
  refine (Finset.sum_le_sum (fun i _ => B.term_le (p.val.len i))).trans ?_
  rw [← Finset.sum_mul]
  exact (Nat.mul_le_mul_right _ p.property.size).trans (allocation s)

end SumProductProof.Second.Book

end

