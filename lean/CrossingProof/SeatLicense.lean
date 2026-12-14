import CrossingProof.SeatCircuit

/- Chapter 8. §8.5. The accepted records are precisely the disjoint union of a blank, a legal row, and the output of the exterior evaluation. Install the checking program and recover the unique script at every seat. -/
set_option autoImplicit false
set_option maxHeartbeats 1630000
noncomputable section
open Classical
namespace SumProductProof.Host.Sim

open Codec
variable {s : Scale} {A : Soup s} (S : Sim A)

variable [s.Ample]

lemma legal_iff (a : Data s) :
    (a = (none,blank s) ∨ a ∈ Set.range S.ofRow ∨ a ∈ Set.range S.ofHeader) ↔ S.Legal a := by
  constructor
  · rintro (rfl|⟨r,rfl⟩|⟨h,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some r,rfl⟩
    · rfl
  · rcases a with ⟨_|h,b⟩
    · rintro ⟨_|r,rfl⟩
      · exact .inl rfl
      · exact .inr (.inl ⟨r,rfl⟩)
    · intro e
      exact .inr (.inr ⟨h,Prod.ext rfl e⟩)

lemma test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  have a := (Easy.id (w:=arityGate s) (k:=0) (dataCodec s)).eq_const (none,blank s)
  have b := S.data.row_fast.image_checked S.make_row S.row_source
  have d := s.fast_headerCodec.image_checked S.make_header S.header_source
  have lens := (fast_data s 0).len_le
  exact ((a.or (b.or d)).congr S.legal_iff).mono (by polycost s)

structure Session where
  input : s.Input
  code : Data s → Script s
  accepted (h : Option s.Header) (v : Packet s) :
    Allowed input h v ↔ S.Legal (h,v.body) ∧ code (h,v.body) = v.script

lemma exists_session : Nonempty S.Session := by
  obtain ⟨x,f,a⟩ := CircuitBook.permissions (c:=dataCodec s) (width_le s)
    (max_le (four_gate s) le_rfl) S.test_legal
  exact ⟨x,f,fun h v => a (h,v.body) v.script⟩

end SumProductProof.Host.Sim

end

