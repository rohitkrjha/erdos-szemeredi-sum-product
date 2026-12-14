import CrossingProof.MoneyRoom
import CrossingProof.RecordCircuit

/- Chapter 8. §8.7. Compute the affine cost coordinates. For a header multiply the shift by the fixed slope. A compressed record consults its short identifier alone for costs and weight. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

lemma tile_digits (i : S.u.D) :
    Digits (fan s) S.tileCode.src (fee s 0) (fun r => S.charge r i) := by
  have a := (Easy.id (w:=fan s) (k:=0) S.tileCode).snd
  intro j
  have v := a.tableBit S.cell_short
    (fun r => ((S.u.kit r.1).charge r.2 i).testBit j)
  rw [Nat.mul_zero,Nat.zero_add] at v
  exact v.mono (s.B_pos _)

lemma tariff_digits : Digits (fan s) S.tileCode.src (fee s 0) S.tariff := by
  have a := (Easy.id (w:=fan s) (k:=0) S.tileCode).snd
  intro j
  have v := a.tableBit S.cell_short (fun r => ((S.u.kit r.1).wt r.2).testBit j)
  rw [Nat.mul_zero,Nat.zero_add] at v
  exact v.mono (s.B_pos _)

lemma price_digits (i : S.u.D) :
    Digits (fan s) B.markCode.src (fee s 0) (fun r => S.prices r i) := by
  have a := (Easy.id (w:=fan s) (k:=0) B.markCode).snd.snd.signed_val
  exact ((Digits.const (k:=0) (S.u.costGate.slope i)).mul a (s.B 500000)
    (fun r => S.price_room r i)).mono (by polycost s)

omit [s.Ample] in
lemma payable : Nat.card S.u.D ≤ room s 0 := S.u.dim.trans (s.B_mono (by decide))

lemma bill_run : Emit s S.rowCode (tiny S.u.D) 4 S.bill.row := by
  have h : Emit s B.markCode (tiny S.u.D) 0 S.prices :=
    .each S.payable S.price_digits (fun i r => S.price_room r i)
  have t : Emit s S.tileCode (tiny S.u.D) 0 S.charge :=
    .each S.payable S.tile_digits (fun i r => S.tile_room r i)
  exact (h.choice Emit.zero).choice t

end SumProductProof.Second.Stage

end

