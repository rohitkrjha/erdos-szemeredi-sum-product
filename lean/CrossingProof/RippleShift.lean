import CrossingProof.NetTrace

/- Chapter 8. §8.5. Add one to every source address by flipping from high to low, while all lower bits still have their original values. The top carry is discarded. -/
set_option autoImplicit false
set_option maxHeartbeats 1460000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

def prev {n : ℕ} (i : Fin n) : Fin n :=
  ⟨if i.val = 0 then n-1 else i.val-1,by split <;> omega⟩

namespace Ripple
def carry (x j : ℕ) := ∀ u < j, x.testBit u = true

lemma carry_next (x j : ℕ) : carry x (j+1) ↔ x%2 = 1 ∧ carry (x/2) j := by
  constructor
  · intro a
    have e := a 0 (Nat.zero_lt_succ _)
    rw [Nat.testBit_zero,decide_eq_true_eq] at e
    exact ⟨e,fun u h => by rw [← Nat.testBit_add_one]; exact a _ (Nat.succ_lt_succ h)⟩
  · rintro ⟨e,a⟩ (_|t) h
    · simp [Nat.testBit_zero,e]
    rw [Nat.testBit_add_one]
    exact a _ (Nat.lt_of_succ_lt_succ h)

lemma plus_bit (x j : ℕ) : (x+1).testBit j = (x.testBit j ^^ decide (carry x j)) := by
  induction j generalizing x with
  | zero =>
    by_cases e : x%2 = 1
    · simp [Nat.testBit_zero,e,carry,show (x+1)%2 = 0 by omega]
    · simp [Nat.testBit_zero,e,carry,show (x+1)%2 = 1 by omega]
  | succ j ih =>
    simp only [carry_next,Nat.testBit_add_one]
    by_cases e : x%2 = 1
    · rw [show (x+1)/2 = x/2+1 by omega]
      simpa [e] using ih (x/2)
    · rw [show (x+1)/2 = x/2 by omega]
      simp [e]

def send (t : ℕ) (i : Pos b) : Pos b :=
  ⟨Nat.ofBits (fun j : Fin b => i.val.testBit j.val ^^ decide (b ≤ t+j.val ∧ carry i.val j.val)),
   Nat.ofBits_lt_two_pow _⟩

lemma send_bit (t : ℕ) (i : Pos b) {j : ℕ} (h : j < b) :
    (send t i).val.testBit j = (i.val.testBit j ^^ decide (b ≤ t+j ∧ carry i.val j)) :=
  testBit_ofBits_fin (fun r : Fin b => i.val.testBit r.val ^^
    decide (b ≤ t+r.val ∧ carry i.val r.val)) ⟨j,h⟩

lemma send_zero (i : Pos b) : send 0 i = i := by
  apply pos_ext
  intro j e
  simp [send_bit _ _ e,not_le.mpr e]

lemma send_last (i : Pos b) : send b (prev i) = i := by
  apply pos_ext
  intro j h
  rw [send_bit _ _ h]
  have e : b ≤ b+j := Nat.le_add_right ..
  simp only [e,true_and,← plus_bit]
  by_cases z : i.val = 0
  · have r : (prev i).val+1 = 2^b := by
      change (if i.val = 0 then 2^b-1 else i.val-1)+1 = _
      rw [ite_eq_left z,Nat.sub_add_cancel (Nat.pow_pos (by decide))]
    rw [r,z,Nat.zero_testBit,Nat.testBit_two_pow,decide_eq_false h.ne']
  have r : (prev i).val+1 = i.val := by
    change (if i.val = 0 then 2^b-1 else i.val-1)+1 = _
    rw [ite_eq_right z,Nat.sub_add_cancel (by omega)]
  rw [r]
end Ripple

end SumProductProof.Host

end

