import CrossingProof.GroupFormat

/- Chapter 8. §8.7. Encode a summary with one header and one fixed-size packet per entry. Expose all bits, including canonical signs, with a fixed bijection of bit positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


abbrev coreCode (s : Scale) := (fin (groupCap s+1)).prod (signed (width s))
abbrev headCode := B.fmt.label.prod (coreCode s)
abbrev blockCode := B.fmt.coord.prod (signed (width s))
abbrev fieldCode (m : Len s) := B.headCode.prod (Codec.pi fun _ : Fin m.val => B.blockCode)
abbrev terminals (m : Len s) := (B.fieldCode m).len
def wordAt {m : Len s} (f : B.Field m) (i : Fin (B.terminals m)) :=
  (B.fieldCode m).val f ((B.fieldCode m).pos.symm i)

lemma term_count (m : Len s) :
    B.terminals m = B.headCode.len + m.val * B.blockCode.len := by
  rw [terminals,fieldCode,len_prod,Separator.Fast.array_length,Nat.card_fin]

lemma term_pos (m : Len s) : 0 < B.terminals m := by
  rw [B.term_count,headCode,len_prod,coreCode,len_prod,len_signed]
  omega

lemma word_inj {m : Len s} : Function.Injective (B.wordAt (m:=m)) := by
  intro a b e
  apply (B.fieldCode m).inj
  funext j
  obtain ⟨i,rfl⟩ := (B.fieldCode m).pos.symm.surjective j
  exact congrFun e i

variable [s.Ample]
lemma count_len (s : Scale) [s.Ample] : Nat.clog 2 (groupCap s+1) ≤ s.B 2 :=
  (Nat.clog_mono_right 2 (Nat.succ_le_succ (one_field s))).trans (small_log s)

lemma head_size : B.headCode.len ≤ s.B 350000 := by
  rw [headCode,len_prod,coreCode,len_prod,len_signed,len_fin]
  have a := count_len s
  have c := B.fmt.key_len
  unfold shortWidth at c
  unfold width
  polycost s

lemma block_size : B.blockCode.len ≤ s.B 350000 := by
  rw [blockCode,len_prod,len_signed]
  have a := B.fmt.coord_len
  unfold shortWidth at a
  unfold width
  polycost s

lemma term_le (m : Len s) :
    B.terminals m ≤ (1+m.val)*s.B 400000 := by
  rw [B.term_count,add_mul,one_mul]
  have h := s.B_mono (show 350000 ≤ 400000 by decide)
  exact Nat.add_le_add (B.head_size.trans h) (Nat.mul_le_mul_left _ (B.block_size.trans h))

end SumProductProof.Second.Book

end

