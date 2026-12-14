import CrossingProof.Partition
import CrossingProof.KeyMass

/- Chapter 8. §8.6. For R at least 2^16 the separator from §8.3 already fits the exponent 1100. Absorb the four extra bits in the round parameter only once. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof.Separator

set_option exponentiation.threshold 4000
set_option maxRecDepth 8500

lemma sharp_growth {a : ℕ} (h : 2^16 ≤ a) :
    65^rounds a * (100*a*4+1) ≤ a^1100 := by
  have ge : 2 ≤ a := by omega
  have one : 1 ≤ a := by omega
  have hi : 2^batches a ≤ a*2^4 := by
    rw [batches,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))
  have c : (2^4)^700 ≤ a^175 := by
    rw [← pow_mul,show 4*700 = 16*175 by decide,pow_mul]
    exact Nat.pow_le_pow_left h _
  have est : 65^rounds a ≤ a^700*a^175 := calc
    _ ≤ (2^7)^rounds a := Nat.pow_le_pow_left (by decide) _
    _ = (2^batches a)^700 := by
      rw [← pow_mul,← pow_mul,show 7*rounds a = batches a * 700 by unfold rounds; omega]
    _ ≤ (a*2^4)^700 := Nat.pow_le_pow_left hi _
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ c
  have factor : 100*a*4+1 ≤ a^2 := by
    have high := Nat.mul_le_mul_right a h
    rw [sq]
    omega
  refine (Nat.mul_le_mul est factor).trans ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right one (by decide)

lemma radial (s : Scale) : 2^16 ≤ s.B shrinkBy := by
  rw [s.B_eq]
  exact Nat.pow_le_pow_right (by decide) ((show 16 ≤ shrinkBy by decide).trans
    (Nat.le_mul_of_pos_right _ s.T_pos))

def scale_scheme (s : Scale) (M : ℕ) : SepScheme M (s.B shrinkBy) (s.B maxPart) :=
  let a := s.B shrinkBy
  scheme M (100*a) (batches a) (rounds a) (by have : 0 < a := s.B_pos _; omega)
    (by omega) (enough a) le_rfl (by rw [maxPart,s.B_mul]; exact sharp_growth (radial s))

end SumProductProof.Separator

end

