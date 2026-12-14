import CrossingProof.Cube
import CrossingProof.SmallCosts

/- Chapter 8. §8.5. Exact exponent arithmetic for polynomial circuit sizes at large scales. A sum of two bounds costs one extra unit in the index of B. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof.Scale

open Filter

abbrev horizon : ℕ := 10^6000
class Ample (s : Scale) : Prop where
  far : horizon ≤ s.T
  logs : s.T ^ horizon < s.B 1

lemma ample_often : ∀ᶠ s in large, s.Ample := by
  filter_upwards [large_T horizon,pow_small horizon] with s h k
  exact ⟨h,k⟩

variable (s : Scale)

lemma tiny [s.Ample] {a : ℕ} (h : a ≤ horizon) : a ≤ s.B 1 :=
  (h.trans (Ample.far (s:=s))).trans s.T_lt.le

lemma log_power [s.Ample] {i : ℕ} (h : i ≤ horizon) : s.T^i ≤ s.B 1 :=
  (Nat.pow_le_pow_right s.T_pos h).trans (Ample.logs (s:=s)).le

lemma two_B : 2 ≤ s.B 1 := by have := s.T_pos; have := s.T_lt; omega

variable {s : Scale} {i j a b k : ℕ}

lemma Bprod (e : a ≤ s.B i) (h : b ≤ s.B j) : a*b ≤ s.B (i+j) :=
  by rw [s.B_add]; exact Nat.mul_le_mul e h

lemma Bsum (e : a ≤ s.B i) (h : b ≤ s.B j) : a+b ≤ s.B (max i j+1) := by
  have q := Nat.add_le_add (e.trans (s.B_mono (le_max_left i j))) (h.trans (s.B_mono (le_max_right i j)))
  rw [← mul_two] at q
  exact q.trans (Bprod le_rfl s.two_B)

lemma Bpow (e : a ≤ s.B i) : a^k ≤ s.B (i*k) := by
  rw [s.B_mul]
  exact Nat.pow_le_pow_left e _

lemma Bpay (e : a ≤ s.B i) (h : i ≤ j) : a ≤ s.B j := e.trans (s.B_mono h)

end SumProductProof.Scale

end

