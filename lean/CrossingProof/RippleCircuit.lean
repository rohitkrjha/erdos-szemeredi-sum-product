import CrossingProof.RippleNetwork

/- Chapter 8. §8.5. Read a carry by testing all lower address bits. Detect the wrap explicitly so the running sums reset at the start. -/
set_option autoImplicit false
set_option maxHeartbeats 1460000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec Bitonic
variable {s : Scale} {α σ : Type} {b h k w l : ℕ} {D : Signals σ}

variable {p : σ → s.pid}
lemma test_carry (a : s.pidCodec.Easy w D k p) (i : Pos h) (j : ℕ) :
    Test w D (j*(k+1)) (fun t => Ripple.carry (slot s h (p t,i)).val j) := by
  refine (test_all_fin (fun r : Fin j => (bit_slot a i r.val).test)).congr fun _ => ?_
  exact ⟨fun g u v => g ⟨u,v⟩,fun g r => g r.val r.isLt⟩

lemma shift_quick (a : s.pidCodec.Easy w D k p) (c : Codec α) :
    (shift (s.L+h) α).Quick c w D p k ((s.L+h)*(k+1)+k+k+1) := by
  intro j i x y f g
  change Fin (s.L+h) at j
  exact Easy.ite ((test_carry a i j.rev.val).mono (Nat.mul_le_mul_right _ j.rev.isLt.le)) g f

lemma test_slot_zero (a : s.pidCodec.Easy w D k p) (i : Pos h) :
    Test w D ((s.L+h)*(k+2)) (fun t => (slot s h (p t,i)).val = 0) := by
  refine (test_all_fin (fun j : Fin (s.L+h) =>
    (bit_slot a i j.val).eq (Bit.const (k:=0) false))).congr fun t => ?_
  constructor
  · intro r
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    by_cases v : j < s.L + h
    · exact r ⟨j,v⟩
    exact high_bit _ (not_lt.mp v)
  intro e j
  rw [e,Nat.zero_testBit]

end SumProductProof.Host

end

