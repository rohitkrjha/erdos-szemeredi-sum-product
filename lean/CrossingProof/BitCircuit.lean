import CrossingProof.RequestCircuit
import CrossingProof.RecordCircuit
import CrossingProof.TagPairOrder

/- Chapter 8. §8.7. Each header and line emits its exact bits tagged with the key and a computed terminal address. The opposite term is the optional stamped terminal bit. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

lemma head_messages (B : Book s) :
    PacketList s B.markCode (msgCode B) (fun a => tab (B.headBit a)) := by
  refine PacketList.many B.headBit (B.head_size.trans (s.B_mono (by decide))) ?_
  intro i
  have a := Easy.id (w:=fan s) (k:=0) B.markCode
  have u : B.headCode.Easy (fan s) B.markCode.src 0 (fun r => (r.1.1,r.2)) :=
    a.fst.fst.prod a.snd
  exact ((a.fst.fst.mono (Nat.zero_le _)).prod
    ((direct_read (c:=tiny B.Pin) a.fst.snd (len_short s) (fun m => B.headPin m i)).mono
      (s.B_pos _))).prod (easy_bool_iff.mpr ((u i).mono (Nat.zero_le _)))

lemma line_messages (B : Book s) :
    PacketList s B.lineCode (msgCode B) (fun a => tab (B.lineBit a)) := by
  refine PacketList.many B.lineBit (B.block_size.trans (s.B_mono (by decide))) ?_
  intro i
  have a := Easy.id (w:=fan s) (k:=0) B.lineCode
  exact ((a.fst.fst.mono (Nat.zero_le _)).prod
    ((direct_read (c:=tiny B.Pin) a.fst.snd (pos_short s) (fun p => B.linePin p i)).mono
      (s.B_pos _))).prod (easy_bool_iff.mpr ((a.snd i).mono (Nat.zero_le _)))

lemma tile_messages : PacketList s S.tileCode (msgCode B) S.offer := by
  have a := Easy.id (w:=fan s) (k:=0) S.tileCode
  rw [funext S.reply_eq]
  exact PacketList.singleton (key_triple a.fst
    (direct_read (c:=((tiny B.Pin).prod bool).option) a.snd S.cell_short S.reply))

lemma bit_run : Emit s S.rowCode (bool.prod (msgCode B)) 6 S.bitCols.row :=
  S.exchange .empty .empty S.tile_messages (head_messages B) (line_messages B) .empty

end SumProductProof.Second.Stage

end

