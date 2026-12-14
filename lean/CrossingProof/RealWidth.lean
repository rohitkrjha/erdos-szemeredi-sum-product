import CrossingProof.PanelScales

/- Chapter 8. §8.4. For arbitrary real α choose the integer scale t by rounding 10000α upwards. There is room for all thirty extra units of the integer-scale encoding. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof.Scale

open Filter

def roundIndex (α : ℝ) := ⌈10000*α⌉₊

variable (s : Scale)

lemma L_pow (n : ℕ) : s.L^n = s.B (10000*n) := (s.B_mul _ _).symm
lemma power_eq (α : ℝ) : (s.L:ℝ)^α = ((s.B 1:ℕ):ℝ)^(10000*α) := by
  have e : s.L = s.B 1 ^ 10000 := by rw [← s.B_mul,one_mul]
  rw [e,Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg (s.B 1))]
  norm_num

lemma power_input (α : ℝ) : ⌈(s.L:ℝ)^α⌉₊ ≤ s.B (roundIndex α) := by
  rw [Nat.ceil_le,s.power_eq]
  have h : (1:ℝ) ≤ s.B 1 := by exact_mod_cast s.B_pos 1
  apply (Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil (10000*α))).trans
  rw [Real.rpow_natCast,← Nat.cast_pow,← s.B_mul,one_mul]
  exact le_rfl

lemma power_output {α : ℝ} (a : 1/100 ≤ α) :
    (s.B (roundIndex α+30) : ℝ) ≤ (s.L:ℝ)^(α+1/100) := by
  rw [s.power_eq]
  have h : (1:ℝ) ≤ s.B 1 := by exact_mod_cast s.B_pos 1
  have j : ((roundIndex α + 30 : ℕ) : ℝ) ≤ 10000*(α+1/100) := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ 10000*α by linarith)
    unfold roundIndex
    push_cast
    linarith
  have b := Real.rpow_le_rpow_of_exponent_le h j
  rw [Real.rpow_natCast,← Nat.cast_pow,← s.B_mul,one_mul] at b
  exact b

lemma L_log : Nat.log 2 s.L = 10000*s.T := by
  rw [L,s.B_eq,Nat.log_pow (by decide)]
lemma fields_le : 1+4*s.T ≤ Nat.log 2 s.L := by
  rw [s.L_log]; have := s.T_pos; omega

lemma fixed_poly (i : ℕ) : s.B i ≤ s.L^i := by
  rw [s.L_pow]
  exact s.B_mono (Nat.le_mul_of_pos_left _ (by decide))

end SumProductProof.Scale

end

