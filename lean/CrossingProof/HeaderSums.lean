import CrossingProof.MoneyRoom
import CrossingProof.BranchLists
import CrossingProof.SideLists

/- Chapter 8. §8.7. The four scalar tests are read from headers only. Apply the integer addition and subtraction circuits with the actual magnitude bounds. Reuse the packet's address for the old row. -/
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
lemma from_mark {f : B.Mark → ℤ} (h : Digits (fan s) B.markCode.src (fee s 0) f)
    (v : ∀ r, (f r).natAbs ≤ amplitude s) :
    Emit s S.rowCode (tiny Unit) 4 (fun r _ => S.onHeaders f r) := by
  have e : (fun r (_ : Unit) => S.onHeaders f r) =
      S.mux (fun r (_ : Unit) => f r) (fun _ => 0) (fun _ => 0) := by
    funext r i
    rcases r with (r|r)|r <;> rfl
  rw [e]
  exact ((Emit.singleton h v).choice Emit.zero).choice Emit.zero

lemma length_run : Emit s S.rowCode (tiny Unit) 4 S.lengthCol.row := by
  have t := (Easy.id (w:=fan s) (k:=0) B.markCode).fst.snd.fin_val.cast
  refine S.from_mark ?_ length_room
  exact ((Digits.const (k:=0) 1).add t _ length_room).mono (by polycost s)

lemma count_run : Emit s S.rowCode (tiny Unit) 4 S.countCol.row :=
  S.from_mark (Easy.id (w:=fan s) (k:=fee s 0) B.markCode).snd.fst.fin_val.cast count_room

lemma min_run : Emit s S.rowCode (tiny Unit) 4 S.minCol.row := by
  have t := (Easy.id (w:=fan s) (k:=0) B.markCode).snd.snd.signed_val
  have g (r : B.Mark) : ((0:ℤ)-r.2.2.val).natAbs ≤ amplitude s := by
    rw [zero_sub,Int.natAbs_neg]
    exact value_room _
  refine S.from_mark ?_ (fun r => by rw [Int.natAbs_neg]; exact value_room _)
  refine (((Digits.const (k:=0) 0).sub t _ g).mono ?_).congr (fun _ => zero_sub _)
  polycost s

omit [s.Ample] in
lemma max_run : Emit s S.rowCode (tiny Unit) 4 S.maxCol.row :=
  S.from_mark (Easy.id (w:=fan s) (k:=fee s 0) B.markCode).snd.snd.signed_val
    (fun _ => value_room _)

omit [s.Ample] in
lemma old_run : Emit s S.rowCode B.fmt.coord 4 S.old.row := by
  have u := (Easy.id (w:=fan s) (k:=fee s 0) B.lineCode).snd
  have z : Emit s B.lineCode B.fmt.coord 0 (fun r => postAt r.2.1 r.2.2.val) :=
    .one u.fst u.snd.signed_val (fun r => value_room _)
  exact (Emit.zero.choice z).choice Emit.zero

lemma previous_run : Emit s S.rowCode (oldCode B) 8 S.previous.row :=
  S.length_run.combine (S.count_run.combine (S.min_run.combine (S.max_run.combine S.old_run)))

end SumProductProof.Second.Stage

end

