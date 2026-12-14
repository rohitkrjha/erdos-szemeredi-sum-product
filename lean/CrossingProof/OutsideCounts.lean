import CrossingProof.MoneyRoom
import CrossingProof.SideLists

/- Chapter 8. §8.7. Post a fixed limit only at the distinguished input position. Copy the original external array without changing the integer amounts. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

lemma at_zero {C : Type} (c : Codec C) [Finite C] (n : Nat.card C ≤ room s 0)
    {f : C → ℤ} (h : ∀ i, (f i).natAbs ≤ amplitude s) :
    Emit s (inputCodec s) c 0 (fun r i => if r.1 = s.zeroID then -f i else 0) := by
  refine .each n ?_ ?_
  · intro i
    have t := (Easy.id (w:=fan s) (k:=0) (inputCodec s)).fst.eq_const s.zeroID
    refine (Digits.ite t (Digits.const (k:=0) (-f i)) (Digits.const (k:=0) 0)).mono ?_
    rw [s.pid_len]
    polycost s
  intro i r
  split
  · rw [Int.natAbs_neg]; exact h i
  exact Nat.zero_le _

lemma outside_cap (f : S.Row → ℤ) {k : ℤ} (a : k.natAbs ≤ amplitude s) :
    Emit s (inputCodec s) (tiny Unit) 0 (cap s f k).ext :=
  at_zero _ (by rw [show Nat.card Unit = 1 by simp]; exact s.B_pos _) (f:=fun _ => k) (fun _ => a)

omit [s.Ample] in
lemma old_ext : Emit s (inputCodec s) B.fmt.coord 0 S.old.ext := by
  let d := B.fmt.inputs
  have a : smallArity s ≤ fan s := s.B_mono (by decide)
  have k : bitBudget s ≤ fee s 0 := s.B_mono (by decide)
  exact Emit.array (d.count.trans (s.B_mono (by decide))) d.dst d.amt
    (fun i => ((d.slot i).widen a).mono k) (fun i => ((d.bits i).widen a).mono k)
    (fun i r => (d.small i r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide))))
    d.spec

lemma budget_cap (s : Scale) [s.Ample] {n} (h : n ≤ s.N * s.B (peak+30000)) :
    (n:ℤ).natAbs ≤ amplitude s := by
  rw [Int.natAbs_natCast]
  exact h.trans ((Nat.mul_le_mul_left s.N (Scale.local_bound (by decide))).trans
    ((sq _).symm.le.trans (D_room s)))

lemma previous_ext : Emit s (inputCodec s) (oldCode B) 4 S.previous.ext := by
  have l : (allowance s:ℤ).natAbs ≤ amplitude s :=
    budget_cap s (Nat.mul_le_mul_left _ (s.B_mono (by unfold peak; omega)))
  have r : (s.D:ℤ).natAbs ≤ amplitude s := by rw [Int.natAbs_natCast]; exact D_room s
  have z : (0:ℤ).natAbs ≤ amplitude s := Nat.zero_le _
  exact (S.outside_cap _ l).combine ((S.outside_cap _ (budget_cap s B.small.cap)).combine
    ((S.outside_cap _ r).combine ((S.outside_cap _ z).combine S.old_ext)))

end SumProductProof.Second.Stage

end

