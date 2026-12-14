import CrossingProof.EmitValues

/- Chapter 8. §8.6. Assemble the sharp local specification for the stamped multiset. Each ordinary and external slot carries its exact destination and amount. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)
open Annotation
variable (h : Narrow B)

open Soup
variable [s.Ample]

def list_in : (B.tag h).soup.Listing B.addrCode (inputCodec s).src
    (fun a => (B.tag h).outside a.1 a.2) where
  I := Bool
  count := by rw [show Nat.card Bool = 2 by simp]; polycost s
  dst b a := (B.tag h).external a b
  amt b _ := -unitSign b
  small b _ := by
    rw [Int.natAbs_neg,unit_abs]
    exact Nat.one_le_pow _ _ (by decide)
  spec := (B.tag h).outside_list
  slot b := (B.emit_external h b).mono (Nat.zero_le _)
  bits _ := .const _

def list_out : (B.tag h).soup.Listing B.addrCode (B.rowCode h).src (B.tag h).charge := by
  letI := Fintype.ofFinite B.D
  exact {
    I := Entries B
    count := B.entries_size h
    dst := fun i r => (B.tag h).whereTo r i
    amt := fun i r => (B.tag h).howMuch r i
    small := B.how_small h
    spec := (B.tag h).inside_list
    slot := fun i => (B.emit_dst h i).mono (Nat.zero_le _)
    bits := B.how_bits h }

def brief : (B.tag h).soup.Brief where
  row := B.rowCode h
  coord := B.addrCode
  label := fin (names s)
  row_len := (B.row_len h).trans (s.B_mono (by decide))
  coord_len := B.addr_len h
  key_len := (fits s (by omega)).trans (s.B_mono (by decide))
  row_fast := B.row_fast h
  key_bits := (B.key_read h).mono (Nat.zero_le _)
  zero _ := rfl
  exp_small r := (B.power_abs h ((B.tag h).plain r)).trans
    (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))
  exp_bits := (B.power_bits h (r:=(B.tag h).plain)
    (Easy.id _).val.self.fst).mono (s.B_mono (by decide))
  wt_bits := (B.digit_record h (r:=(B.tag h).plain)
    (Easy.id _).val.self.fst B.L.wt).mono (by polycost s)
  entries := B.list_out h
  inputs := B.list_in h

end SumProductProof.First.Library

end

