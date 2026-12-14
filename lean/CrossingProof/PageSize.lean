import CrossingProof.PageRows

/- Chapter 8. §8.7. The ordinal and its packet count form a short pair. Use a nonuniform binary enumeration of these pairs, so address arithmetic can later be evaluated on short codes. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


abbrev markCode := (B.fmt.label.prod (fin (listCap s+1))).prod (coreCode s)
abbrev lineCode := (B.fmt.label.prod (tiny (Pos s))).prod B.blockCode
abbrev pageCode := B.markCode.sum B.lineCode

def position (r : Pos s) : Len s × Len s :=
  (r.1,⟨r.2.val,r.2.isLt.trans r.1.isLt⟩)

lemma pos_inj : Function.Injective (position (s:=s)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have eq : i = j := congrArg Prod.fst e
  subst j
  have f : a.val = b.val := congrArg (fun t => t.2.val) e
  rw [Fin.ext f]

variable [s.Ample]
lemma pos_size (s : Scale) [s.Ample] : Nat.card (Pos s) ≤ s.B (2*(listDegree+2)) := by
  have h := Nat.card_le_card_of_injective _ (pos_inj (s:=s))
  rw [Nat.card_prod,Nat.card_fin] at h
  apply h.trans
  have e : listCap s+1 ≤ s.B (listDegree+2) := by unfold listCap; polycost s
  rw [two_mul,s.B_add]
  exact Nat.mul_le_mul e e

lemma pos_bits (s : Scale) [s.Ample] : (tiny (Pos s)).len ≤ s.B 2 := by
  rw [len_tiny]
  exact Scale.local_log (pos_size s) (by decide)

lemma page_len : B.pageCode.len ≤ s.B 400000 := by
  rw [pageCode,len_sum,markCode,len_prod,len_prod,coreCode,len_prod,len_signed,len_fin,len_fin,
    lineCode,len_prod,len_prod]
  have a := B.fmt.key_len
  have d := small_log s
  have g := count_len s
  have c := B.block_size
  have r := pos_bits s
  unfold shortWidth at a
  unfold width
  polycost s

end SumProductProof.Second.Book

end

