import CrossingProof.NameLimits

/- Chapter 8. §8.6. The actual certificate alphabet, endpoint test and key projection for the R^1100 scheme. The large name ceiling enters the circuit only via its binary length. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

variable (s : Scale) [s.Ample]

abbrev stampCode : Codec (scale_scheme s (names s)).alphabet :=
  alphabet (names s) (steps s)

variable {w : ℕ}

lemma schedule_ok (w : ℕ) :
    4*names s+1 ≤ 2^(schedule s w).fuel 0 ∧ 100*radius s ≤ 2^(schedule s w).fuel 0 ∧
      steps s+1 ≤ (schedule s w).fuel 0 := by
  have a : base (names s) (radius s) ≤ (schedule s w).fuel 0 :=
    (base_size s).trans (s.B_mono (show 10010 ≤ budget 0 by decide))
  have g := Nat.pow_le_pow_right (by decide : 0 < 2) a
  exact ⟨(room ..).trans g,(parameter ..).trans g,(steps_le s).trans
    (s.B_mono (by decide : 7 ≤ budget 0))⟩

lemma stampFast : (stampCode s).Fast w (s.B 202000) :=
  ((recognize (schedule_ok s w).1 (schedule_ok s w).2.2).fast).mono (label_cost s w)

omit [s.Ample] in
lemma stampKey {k : ℕ} :
    (Codec.fin (names s)).Easy w (stampCode s).src k (scale_scheme s (names s)).key :=
  key_easy

lemma stampLen : (stampCode s).len ≤ s.B 10040 := by
  have hi := input_length s
  rw [input,Codec.len_prod] at hi
  exact (Nat.le_add_left _ _).trans hi

lemma stampTest :
    SumProductProof.Test w ((Codec.fin (names s)).prod (stampCode s)).env.src
      (s.B 950000) (scale_scheme s (names s)).test := by
  have a : (input (names s) (steps s)).len ≤ (schedule s w).span 12 :=
    (input_length s).trans (s.B_mono (by decide : 10040 ≤ width 12))
  exact (test_easy a (schedule_ok s w).2.1 (schedule_ok s w).2.2).mono (top_cost s w)

end SumProductProof.Separator.Fast

end

