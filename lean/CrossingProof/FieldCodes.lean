import CrossingProof.EntryList
import CrossingProof.DeltaDigits

/- Chapter 8. §8.6. Fields use disjoint binary tags for input positions, affine counters and directed colors. Computing every destination and its reverse takes only projections and constants. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)
open Annotation
variable (h : Narrow B)

abbrev markCode (s : Scale) := bool.prod (Soup.inputCodec s)
abbrev pointCode := B.color.prod Codec.port
abbrev pairCode := B.pointCode.prod B.pointCode
abbrev addrCode := (markCode s).sum ((tiny B.D).sum B.pairCode)

lemma emit_external (b : Bool) :
    B.addrCode.Easy (ar s) (Soup.inputCodec s).src 0 (fun a => (B.tag h).external a b) :=
  ((Easy.const b).prod (.id _)).inl

lemma emit_wire (i : Port) :
    B.pairCode.Easy (ar s) (B.rowCode h).src 0 (fun r => (B.tag h).wire r i) := by
  have e := (Easy.id (w:=ar s) (k:=0) (B.rowCode h)).val
  exact (e.self.prod (.const i)).prod (e.nbr i)

lemma emit_dst (i : Entries B) :
    B.addrCode.Easy (ar s) (B.rowCode h).src 0 (fun r => (B.tag h).whereTo r i) := by
  rcases i with b | (d | ⟨j,b⟩)
  · have e := (Easy.id (w:=ar s) (k:=0) (B.rowCode h)).val.self.fst.fst
    exact ((Easy.const b).prod (e.fst.prod e.snd.fst)).inl
  · exact (Easy.const d).inl.inr
  · have u := B.emit_wire h j
    cases b
    · exact (u.snd.prod u.fst).inr.inr
    · exact u.inr.inr

variable [s.Ample]
include h
lemma addr_len : B.addrCode.len ≤ s.B 20000 := by
  have e : (tiny B.D).len ≤ s.B 2 := by
    rw [len_tiny]
    exact Scale.local_log h.dim (by decide)
  have c := stampLen s
  have t := B.short h
  have u : s.pinCodec.len ≤ s.B 10010 := s.pin_len.trans (by polycost s)
  simp only [addrCode,markCode,pairCode,pointCode,Soup.inputCodec,len_sum,len_prod,
    len_bool,len_port,s.pid_len]
  polycost s

lemma entries_size : Nat.card (Entries B) ≤ s.B 20000 := by
  have := h.dim
  rw [Entries,Nat.card_sum,Nat.card_sum,Nat.card_prod,Nat.card_fin,show Nat.card Bool = 2 by simp]
  polycost s

end SumProductProof.First.Library

end

