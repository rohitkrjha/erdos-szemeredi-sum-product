import CrossingProof.FillFields
import CrossingProof.CombinedChannels
import CrossingProof.RowDecoder
import CrossingProof.WeightDecoder

/- Chapter 8. §8.7. Bound both simultaneous circuits by the host budget. All fields of every padded posting are produced, including the threshold at that address. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

lemma padded {X : Type} {x : Codec X} {q : X → S.Coord → ℤ}
    (a : Emit s x S.coordCode 11 q) :
    ∃ p : S.output.Postings q, Makes (fan s) x.src (s.B 6000000) (p.outputs S.coordCode) := by
  obtain ⟨p,h⟩ := Emit.pad (A:=S.output) a
  refine ⟨p,?_⟩
  have u (j) := (((h j).1.make.union (S.threshold_bit (h j).1)).union
    ((h j).2.low (fields s+2)))
  refine (Makes.iUnion u).mono ?_
  rw [Nat.card_fin]
  have e := S.coord_len
  unfold fields at *
  polycost s

theorem bounded : S.output.Bounded := by
  obtain ⟨r,hr⟩ := S.padded S.all_run
  obtain ⟨p,hp⟩ := S.padded (S.all_ext.mono (show 6 ≤ 11 by decide))
  refine ⟨⟨S.rowCode,S.coordCode,S.row_fast.len_le,S.coord_len,
    S.row_fast.mono (s.B_mono (by decide)),S.exp_small,r,p,?_,
    hp.mono (s.B_mono (by decide))⟩⟩
  refine ((hr.union (S.wt_digits.low 2)).union (S.exp_digits.low (fields s+2))).mono ?_
  unfold fields
  polycost s

end SumProductProof.Second.Stage

end

