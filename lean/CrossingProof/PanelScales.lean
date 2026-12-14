import Mathlib

/- Chapter 8. §8.4. Let T denote the manuscript parameter t₀ and put B(i) = 2^(iT). Keep B symbolic for large exponents. The address length is exactly B(10000). -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

structure Scale where
  T : ℕ
  B : ℕ → ℕ
  B_eq : ∀ i, B i = 2^(i*T)
  T_pos : 0 < T

namespace Scale
variable (s : Scale)
def ofNat (t : ℕ) (h : 0 < t) : Scale := ⟨t,fun i => 2^(i*t),fun _ => rfl,h⟩
abbrev L := s.B 10000
def N := 2 ^ s.L
abbrev D := s.N ^ 2

lemma B_zero : s.B 0 = 1 := by simp [s.B_eq]
lemma B_one : s.B 1 = 2^s.T := by simp [s.B_eq]
lemma B_pos (i : ℕ) : 0 < s.B i := by rw [s.B_eq]; positivity
lemma B_add (i j : ℕ) : s.B (i+j) = s.B i * s.B j := by
  rw [s.B_eq,s.B_eq,s.B_eq,add_mul,pow_add]
lemma B_mul (i j : ℕ) : s.B (i*j) = s.B i ^ j := by
  rw [s.B_eq,s.B_eq,← pow_mul,mul_right_comm]
lemma B_strictMono : StrictMono s.B := by
  intro i j a
  rw [s.B_eq,s.B_eq]
  exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_right a s.T_pos)
lemma B_mono : Monotone s.B := s.B_strictMono.monotone
lemma L_pos : 0 < s.L := s.B_pos _
lemma N_pos : 0 < s.N := Nat.pow_pos (by decide)
lemma T_lt : s.T < s.B 1 := by rw [s.B_one]; exact Nat.lt_two_pow_self
lemma B_le_N {i : ℕ} (a : i ≤ s.T) : s.B i < s.N := by
  rw [s.B_eq]
  apply Nat.pow_lt_pow_right (by decide)
  have h := (Nat.mul_le_mul_right s.T a).trans_lt (Nat.mul_self_lt_mul_self s.T_lt)
  rw [← s.B_add] at h
  exact h.trans_le (s.B_mono (by decide))
lemma T_lt_L : s.T < s.L := s.T_lt.trans_le (s.B_mono (by decide))

open Filter
abbrev large : Filter Scale := comap Scale.T atTop
lemma large_T (i : ℕ) : ∀ᶠ s in large, i ≤ s.T :=
  eventually_comap.mpr ((eventually_ge_atTop i).mono fun _ h _ e => e.symm ▸ h)
lemma large_B (i : ℕ) : ∀ᶠ s in large, i ≤ s.B 1 :=
  (large_T i).mono fun s a => a.trans s.T_lt.le
lemma threshold {P : Scale → Prop} (h : ∀ᶠ s in large, P s) :
    ∃ t, ∀ s : Scale, t ≤ s.T → P s := by
  obtain ⟨t,a⟩ := eventually_atTop.mp (eventually_comap.mp h)
  exact ⟨t,fun s u => a _ u s rfl⟩
lemma by_nat {P : Scale → Prop} (h : ∀ᶠ s in large, P s) :
    ∀ᶠ t : ℕ in atTop, ∃ s : Scale, s.T = t ∧ P s := by
  obtain ⟨u,g⟩ := threshold h
  filter_upwards [eventually_ge_atTop u,eventually_gt_atTop 0] with t a b
  exact ⟨ofNat t b,rfl,g _ a⟩
end Scale

end SumProductProof

end

