import CrossingProof.IndexedOutputs
import CrossingProof.FinalCodes

/- Chapter 8. §8.7. Uniform bound on the magnitudes of header fields, profile caps, record charges and slopes. These estimates hold even on rows that never occur in a valid multiset. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

omit [s.Ample] in
lemma value_room (a : Amount s) : a.val.natAbs ≤ amplitude s :=
  a.property.trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))

lemma list_room (s : Scale) [s.Ample] : listCap s + 1 ≤ amplitude s :=
  (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) ((small_log s).trans (s.B_mono (by decide))))

lemma length_room (r : B.Mark) : (1+(r.1.2.val : ℤ)).natAbs ≤ amplitude s := by
  have a : r.1.2.val + 1 ≤ listCap s+1 := r.1.2.isLt
  rw [add_comm,← Int.natCast_one,← Nat.cast_add,Int.natAbs_natCast]
  exact a.trans (list_room s)

lemma count_room (r : B.Mark) : (r.2.1.val : ℤ).natAbs ≤ amplitude s := by
  rw [Int.natAbs_natCast]
  have a : r.2.1.val ≤ groupCap s := Nat.le_of_lt_succ r.2.1.isLt
  exact a.trans ((one_field s).trans ((Nat.le_succ _).trans (list_room s)))

lemma D_room (s : Scale) [s.Ample] : s.D ≤ amplitude s := by
  rw [Scale.D,Scale.N,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by polycost s)

omit [s.Ample] in
lemma tile_room (r : S.Tile) (i : S.u.D) : (S.charge r i).natAbs ≤ amplitude s := by
  have a := (S.u.tiny r.2.1).charge r.2.2 i
  rw [← Int.natCast_natAbs] at a
  exact (Int.ofNat_le.mp a).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))

omit [s.Ample] in
lemma price_room (r : B.Mark) (i : S.u.D) : (S.prices r i).natAbs ≤ amplitude s := by
  have h := S.u.slope i
  rw [← Int.natCast_natAbs] at h
  rw [prices,Int.natAbs_mul]
  have l : (S.u.costGate.slope i).natAbs ≤ 1 := Int.ofNat_le.mp h
  exact (Nat.mul_le_mul l (value_room r.2.2)).trans (one_mul _).le

end SumProductProof.Second.Stage

end

