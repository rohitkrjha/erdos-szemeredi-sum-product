import CrossingProof.BitCircuit
import CrossingProof.PortCircuit
import CrossingProof.SideLists

/- Chapter 8. §8.7. The five structural tests have simultaneous output lists. On the external input no postings are needed for any of these five tests. -/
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
lemma header_run : Emit s S.rowCode B.fmt.label 4 S.headerCols.row := by
  have a : Emit s B.markCode B.fmt.label 0 (fun r => postAt r.1.1 1) :=
    Emit.one (Easy.id (w:=fan s) (k:=fee s 0) B.markCode).fst.fst
      (.const _) (fun _ => amplitude_pos s)
  exact (a.choice Emit.zero).choice Emit.zero

lemma inside_run : Emit s S.rowCode S.insideCode 10 S.inside.row :=
  S.header_run.combine (S.chain_run.combine (S.root_run.combine (S.bit_run.combine S.color_run)))

omit [s.Ample] in
lemma inside_ext : Emit s (inputCodec s) S.insideCode 0 S.inside.ext := by
  have z : S.inside.ext = fun _ => 0 := by
    funext p j
    rcases j with a|(a|(a|(a|a))) <;> rfl
  rw [z]
  exact Emit.zero

end SumProductProof.Second.Stage

end

