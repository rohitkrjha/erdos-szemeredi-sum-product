import CrossingProof.ShortTable
import CrossingProof.SharpChecker
import CrossingProof.PacketRecords

/- Chapter 8. §8.6. The address, input bit, pin and compressed record fit in the name. The name is an injection on all stamped records. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)

abbrev code := s.headerCodec.prod (tiny B.L.R)
abbrev ar (s : Scale) := s.B 400

lemma short (h : Narrow B) : (tiny B.L.R).len ≤ s.B 200 := by
  rw [len_tiny,Nat.clog_le_iff_le_pow (by decide)]
  exact h.records

lemma code_len (h : Narrow B) : B.code.len ≤ 10*s.L := by
  rw [code,len_prod]
  have := (B.short h).trans (s.B_mono (show 200 ≤ 10000 by decide))
  have := s.header_len
  have := s.B_pos 10000
  unfold Scale.L at *
  omega

def number (h : Narrow B) : B.Row ↪ Fin (names s) :=
  B.code.encNat.trans (Fin.castLEEmb (Nat.pow_le_pow_right (by decide) (B.code_len h)))

def tag (h : Narrow B) : Annotation B (names s) (s.B shrinkBy) (s.B maxPart) :=
  ⟨scale_scheme s (names s),B.number h⟩

lemma name_easy (h : Narrow B) {σ : Type} {D : Signals σ} {w k : ℕ} {x : σ → B.Row}
    (u : B.code.Easy w D k x) :
    (fin (names s)).Easy w D k (fun t => (B.tag h).name (x t)) :=
  u.encNat.renumber (Nat.pow_le_pow_right (by decide) (B.code_len h))

variable [s.Ample]
lemma code_fast (h : Narrow B) : B.code.Fast (ar s) (s.B 10040) := by
  refine (s.fast_headerCodec.prod (fast_tiny _)).mono ?_
  have a := B.short h
  rw [len_tiny] at a
  polycost s

end SumProductProof.First.Library

end

