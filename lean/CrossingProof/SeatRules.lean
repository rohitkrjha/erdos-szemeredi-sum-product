import CrossingProof.BoxAddresses
import CrossingProof.SlotCounts

/- Chapter 8. §8.5. Encode an occupied row, the unique trailing empty seat, or the exterior input. Only the all-zero address posts the cap and pin offsets. -/
set_option autoImplicit false
set_option maxHeartbeats 1630000
noncomputable section
open Classical
namespace SumProductProof.Host.Sim

open Codec
variable {s : Scale} {A : Soup s} (S : Sim A)

def unit : Weight := ⟨1,by decide⟩
def zeroAmt : Amt s := ⟨0,by simp⟩
def oneAmt : Amt s := ⟨1,Nat.pow_pos (by decide : 0 < (2:ℕ))⟩
def opposite (a : Amt s) : Amt s := ⟨-a.val,by rw [Int.natAbs_neg]; exact a.property⟩

def blank (s : Scale) : Payload s :=
  ⟨true,fun _ => false,unit, fun _ => zeroAmt,fun _ => ((false,fun _ => false),zeroAmt)⟩
@[simp] lemma blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt,blank,zeroAmt]

def three (q a : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then q else if j = 1 then a else opposite a

def exponent (r : A.Row) : Amt s := ⟨A.exp r,S.data.exp_small r⟩

def row (r : A.Row) : Payload s where
  empty := false
  label := S.data.row.patch (S.data.row.intoFin S.data.row_len) r
  wt := ⟨A.weight r,by
    have b := A.weight_bound r
    rw [abs_le] at b
    omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.data.ordinary r

def padded (a : Option A.Row) : Payload s := a.elim (blank s) S.row

lemma padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|t) e
  · rfl
  · cases congrArg Payload.empty e
  · cases congrArg Payload.empty e
  exact congrArg some (patch_injective _ (congrArg Payload.label e))

def base (s : Scale) : s.pid := fun _ => false
variable [s.Ample]

def cap : Amt s := ⟨-(A.cap : ℤ),by
  rw [Int.natAbs_neg,Int.natAbs_natCast]
  exact (show A.cap ≤ s.N * s.B slotExp from S.small).trans (input_bounds s).1⟩

def pin (i : s.Pin) : Amt s := ⟨i.val,by
  rw [Int.natAbs_natCast]
  exact (Nat.le_of_lt_succ i.isLt).trans (input_bounds s).2⟩

def exterior (h : s.Header) : Payload s where
  empty := false
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.data.outside (h.1,h.2.1)

def Legal : Data s → Prop
  | (none,a) => a ∈ Set.range S.padded
  | (some h,a) => S.exterior h = a

end SumProductProof.Host.Sim

end

