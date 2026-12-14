import CrossingProof.FieldCodes
import CrossingProof.BriefSpec

/- Chapter 8. §8.6. Each list entry comes from one affine test or is a signed unit switched by a single bit. The external signs are reversed. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)
open Annotation
variable (h : Narrow B)

lemma unit_abs (b : Bool) : (unitSign b).natAbs = 1 := by cases b <;> rfl
variable [s.Ample]
lemma how_small (i : Entries B) (r : (B.tag h).Row) :
    ((B.tag h).howMuch r i).natAbs ≤ 2^(Soup.shortWidth s) := by
  have p : 1 ≤ 2^(Soup.shortWidth s) := Nat.one_le_pow _ _ (by decide)
  rcases i with b | (d | ⟨j,b⟩)
  · simp only [howMuch,Sum.elim_inl]
    split
    · exact (unit_abs b).le.trans p
    · exact Nat.zero_le _
  · exact (B.delta_abs h ((B.tag h).plain r) d).trans
      (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))
  · exact (unit_abs b).le.trans p

lemma how_bits (i : Entries B) :
    Digits (ar s) (B.rowCode h).src (Soup.bitBudget s) (fun r => (B.tag h).howMuch r i) := by
  have v := (Easy.id (w:=ar s) (k:=0) (B.rowCode h)).val.self.fst
  rcases i with b | (d | ⟨j,b⟩)
  · have a := B.table h (r:=(B.tag h).plain) v.snd B.first
    exact (Digits.ite a (.const (k:=0) (unitSign b)) (.const (k:=0) 0)).mono (by polycost s)
  · exact B.delta_bits h v d
  · exact Digits.const (unitSign b)

end SumProductProof.First.Library

end

