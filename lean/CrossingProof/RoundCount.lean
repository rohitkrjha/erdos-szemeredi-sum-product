import CrossingProof.Iteration

/- Chapter 8. §8.3. A concrete logarithmic number of rounds. The resulting ceiling on the part size and on the genus coefficient is an absolute power of R. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

def batches (a : ℕ) := Nat.log 2 a + 4
def rounds (a : ℕ) := 100*batches a

lemma enough (a : ℕ) : 8*a ≤ 2^batches a := by
  have q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  rw [pow_succ] at q
  rw [batches,pow_add]
  omega

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8192 in
lemma growth {a : ℕ} (ha : 2 ≤ a) :
    65^rounds a * (100*a*4+1) ≤ a^3510 := by
  have low : 2^batches a ≤ a^5 := by
    rw [batches,pow_add,show (5:ℕ) = 1+4 from rfl,pow_add a,pow_one]
    exact Nat.mul_le_mul (Nat.pow_log_le_self 2 (by omega)) (Nat.pow_le_pow_left ha _)
  have height : 65^rounds a ≤ a^3500 := calc
    _ ≤ (2^7)^rounds a := Nat.pow_le_pow_left (by decide) _
    _ = (2^batches a)^700 := by
      have e : 7*rounds a = batches a*700 := by unfold rounds;omega
      exact (pow_mul (2:ℕ) 7 (rounds a)).symm.trans
        ((congrArg (fun t : ℕ => (2:ℕ)^t) e).trans (pow_mul _ _ _))
    _ ≤ (a^5)^700 := Nat.pow_le_pow_left low _
    _ = _ := by rw [← pow_mul]
  have factor : 100*a*4+1 ≤ a^10 := by
    have f := Nat.mul_le_mul_right a (Nat.pow_le_pow_left ha 9)
    rw [pow_succ a 9]
    omega
  rw [show (3510:ℕ) = 3500+10 from rfl,pow_add]
  exact Nat.mul_le_mul height factor

end SumProductProof.Separator

end

