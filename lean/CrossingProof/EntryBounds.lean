import CrossingProof.FullRow

/- Chapter 8. §8.6. Each local integer is bounded by three times N². This estimate includes the unique root which supplies the shift and both affine offsets. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)

variable [s.Ample]

lemma room_for_entries (s : Scale) [s.Ample] : 3*s.D ≤ 2^(s.B 10020) := by
  have e : s.D = 2^(2*s.L) := by rw [Scale.D,Scale.N,← pow_mul,mul_comm]
  rw [e]
  refine (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by polycost s)

omit [s.Ample] in
lemma raw_abs (h : Narrow B) (r : B.Row) (d : B.D) : (B.L.charge r.2 d).natAbs ≤ s.D := by
  have a : 2^(s.B 1) ≤ s.D :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (s.B_mono (show 1 ≤ 10000 by decide))).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) s.N)
  have c := h.charge r.2 d
  rw [← Int.natCast_natAbs] at c
  exact (Int.ofNat_le.mp c).trans a

omit [s.Ample] in
lemma scaled_abs (h : Narrow B) (i : s.Pin) (d : B.D) :
    (B.C.slope d * (-(i.val : ℤ))).natAbs ≤ s.D := by
  rw [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast]
  have e := h.slope d
  rw [← Int.natCast_natAbs] at e
  exact (Nat.mul_le_mul (show (B.C.slope d).natAbs ≤ 1 by omega)
    (Nat.le_of_lt_succ i.isLt)).trans (one_mul _).le

omit [s.Ample] in
lemma adjust_abs (h : Narrow B) (i : s.Pin) (d : B.D) :
    (B.adjust i d).natAbs ≤ 2*s.D := by
  have a := B.scaled_abs h i d
  have e := h.limit d
  rw [← Int.natCast_natAbs] at e
  unfold adjust
  omega

lemma power_abs (h : Narrow B) (r : B.Row) :
    (B.power r).natAbs ≤ 2^(s.B 10020) := by
  have a := B.raw_abs h r B.C.τ
  have b := r.1.2.2.isLt
  apply le_trans _ (room_for_entries s)
  unfold power
  split <;> omega

lemma delta_abs (h : Narrow B) (r : B.Row) (d : B.D) :
    (B.delta r d).natAbs ≤ 2^(s.B 10020) := by
  apply le_trans _ (room_for_entries s)
  have a := B.raw_abs h r d
  have b := B.adjust_abs h r.1.2.2 d
  rw [delta,Pi.add_apply]
  split
  · omega
  · rw [Pi.zero_apply]
    omega

end SumProductProof.First.Library

end

