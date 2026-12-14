import CrossingProof.StructureCircuits
import CrossingProof.HeaderSums
import CrossingProof.OutsideCounts
import CrossingProof.ChargeDigits

/- Chapter 8. §8.7. The two output arrays combine the structural tests, inherited tests and common charges. The threshold is just the active tag of the header key, since the inherited thresholds all vanish. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

lemma bill_ext : Emit s (inputCodec s) (tiny S.u.D) 0 S.bill.ext := by
  refine at_zero _ S.payable (f:=S.u.costGate.limit) ?_
  intro i
  have h := S.u.limit i
  rw [← Int.natCast_natAbs] at h
  exact (Int.ofNat_le.mp h).trans (D_room s)

lemma all_run : Emit s S.rowCode S.coordCode 11 S.output.charge :=
  S.inside_run.combine (S.previous_run.combine S.bill_run)

lemma all_ext : Emit s (inputCodec s) S.coordCode 6
    (fun p => S.output.extCharge p.1 p.2) :=
  S.inside_ext.combine (S.previous_ext.combine S.bill_ext)

omit [s.Ample] in
lemma threshold_bit {X : Type} {w k : ℕ} {D : Signals X} {f : X → S.Coord}
    (h : S.coordCode.Easy w D k f) :
    Bit w D k (fun r => S.output.threshold (f r)) := by
  refine (h.getLeft? (.inr (.inl (.inl ())))).congr ?_
  intro r
  change S.coordCode.val (f r) (.inl (.inr (.inl (.inl ())))) = S.output.threshold (f r)
  rcases f r with (a|(a|(a|(a|a))))|((a|(a|(a|(a|a))))|a)
  all_goals first | rfl | exact (B.fmt.zero _).symm

end SumProductProof.Second.Stage

end

