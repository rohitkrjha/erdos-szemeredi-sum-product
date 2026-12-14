import CrossingProof.HalfBlocks

/- Chapter 8. §8.5. Flip exactly one position bit. The top bit exchanges the halves and every lower bit acts within its own half. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

def flip (j : Fin b) (i : Pos b) : Pos b :=
  ⟨Nat.ofBits (fun t : Fin b => i.val.testBit t.val ^^ decide (j.val = t.val)),
    Nat.ofBits_lt_two_pow _⟩

lemma flip_bit (j : Fin b) (i : Pos b) (t : ℕ) :
    (flip j i).val.testBit t = (i.val.testBit t ^^ decide (j.val = t)) := by
  by_cases h : t < b
  · exact testBit_ofBits_fin (fun a : Fin b => i.val.testBit a.val ^^ decide (j.val = a.val)) ⟨t,h⟩
  simp only [high_bit _ (not_lt.mp h),decide_eq_false (by omega : j.val ≠ t),Bool.xor_false]

@[simp] lemma flip_twice (j : Fin b) (i : Pos b) : flip j (flip j i) = i := by
  apply pos_ext
  intro t _
  rw [flip_bit,flip_bit]
  cases i.val.testBit t <;> cases decide (j.val = t) <;> rfl

lemma left_bit (i : Pos b) (t : ℕ) : (left i).val.testBit t = i.val.testBit t := rfl
lemma right_bit (i : Pos b) {t : ℕ} (h : t < b+1) :
    (right i).val.testBit t = if b = t then true else i.val.testBit t := by
  rw [show (right i).val = 2^b*1+i.val by simp [right,add_comm],
      Nat.testBit_two_pow_mul_add _ i.isLt]
  by_cases r : b = t
  · subst t
    simp
  rw [ite_eq_left (by omega),ite_eq_right r]

lemma top_left (i : Pos b) : flip (Fin.last b) (left i) = right i := by
  apply pos_ext
  intro t h
  rw [flip_bit,left_bit,right_bit _ h,Fin.val_last]
  by_cases e : b = t
  · subst t
    simp [high_bit i le_rfl]
  simp [e]

lemma top_right (i : Pos b) : flip (Fin.last b) (right i) = left i := by
  rw [← top_left,flip_twice]

lemma below_left (j : Fin b) (i : Pos b) : flip j.castSucc (left i) = left (flip j i) := by
  apply pos_ext
  intro t _
  rw [flip_bit,left_bit,left_bit,flip_bit]
  rfl

lemma below_right (j : Fin b) (i : Pos b) : flip j.castSucc (right i) = right (flip j i) := by
  apply pos_ext
  intro t h
  rw [flip_bit,right_bit _ h,right_bit _ h,flip_bit,Fin.val_castSucc]
  split
  · simp [show j.val ≠ t by omega]
  · rfl

end SumProductProof.Bitonic

end

