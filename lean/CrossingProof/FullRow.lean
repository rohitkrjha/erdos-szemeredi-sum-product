import CrossingProof.TaggedWords
import CrossingProof.CheckPort

/- Chapter 8. §8.6. A word is a legal annotated row precisely when its stamped records pass the port checks and their names and annotations pass the partition test. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)

abbrev color := B.code.prod (stampCode s)
abbrev rowCode (h : Narrow B) : Codec (B.tag h).Row :=
  B.color.env.subtype (B.tag h).legal

lemma key_read (h : Narrow B) :
    (fin (names s)).Easy (ar s) (B.rowCode h).src 0 (B.tag h).key := by
  have data := (Easy.id (w:=ar s) (k:=0) (B.rowCode h)).val.self.snd
  have e := (stampKey s (k:=0) (w:=ar s)).comp data
  rw [Nat.mul_zero,Nat.zero_add] at e
  exact e

variable [s.Ample]
lemma color_len (h : Narrow B) : B.color.len ≤ s.B 10100 := by
  rw [color,len_prod]
  have a : B.code.len ≤ s.B 10020 := (B.code_len h).trans (by polycost s)
  have z := stampLen s
  polycost s

lemma row_len (h : Narrow B) : (B.rowCode h).len ≤ s.B 10200 := by
  change B.color.env.len ≤ _
  rw [len_env]
  have := B.color_len h
  polycost s

lemma license (h : Narrow B) :
    Test (ar s) B.color.env.src (s.B 951000) (B.tag h).legal := by
  have u := Easy.id (w:=ar s) (k:=0) B.color.env
  have g : B.code.env.Easy (ar s) B.color.env.src 0 (Env.map Prod.fst) :=
    easy_env_iff.mpr ⟨u.self.fst,fun i => (u.nbr i).fst.fst.prod (u.nbr i).snd⟩
  have f : ((fin (names s)).prod (stampCode s)).env.Easy (ar s) B.color.env.src 0
      (Env.map (B.tag h).label) :=
    easy_env_iff.mpr ⟨(B.name_easy h u.self.fst).prod u.self.snd,
      fun i => ((B.name_easy h (u.nbr i).fst.fst).prod (u.nbr i).fst.snd).prod (u.nbr i).snd⟩
  refine ((B.check_easy h g).and ((stampTest s).comp f)).mono ?_
  rw [Nat.mul_zero,Nat.zero_add]
  polycost s

lemma row_fast (h : Narrow B) : (B.rowCode h).Fast (ar s) (s.B 952000) := by
  have raw := ((B.code_fast h).prod (stampFast s)).env
  refine (raw.restrict ((B.license h).congr ?_)).mono (by polycost s)
  intro x
  exact ⟨fun hx => ⟨⟨x,hx⟩,rfl⟩,by rintro ⟨r,rfl⟩; exact r.2⟩

end SumProductProof.First.Library

end

