import CrossingProof.PanelScales
import CrossingProof.RoundConstants

/- Chapter 8. §8.4. Use a stronger final volume bound NZ′B(1), where NZ′ bounds the number of terminals. The width grows by 2^20 and charge capacity by K+2 per round. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

namespace Params
variable (p : Params)
def area (m : ℕ) (s : Scale) (r : ℕ) := 12^r * s.B m
def width (t : ℕ) (s : Scale) (r : ℕ) := (2^20)^r * s.B (t+1)
def cap (t : ℕ) (s : Scale) (r : ℕ) := (p.K+2)^r * s.B (t+50)
def dim (r : ℕ) := 1+4*r
def terminals (z : ℕ) (s : Scale) := s.N*s.B z
def quota (z : ℕ) (s : Scale) (r : ℕ) := p.a^(s.T-r) * (terminals z s * s.B 1)
variable (m z t : ℕ) (s : Scale)

lemma width_mono : Monotone (width t s) := fun _ _ a =>
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) a)
lemma start_width (r : ℕ) : s.B (t+1) ≤ width t s r := by
  simpa [width] using width_mono t s (Nat.zero_le r)
lemma area_mono : Monotone (area m s) := fun _ _ a =>
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) a)
lemma cap_mono : Monotone (p.cap t s) := fun _ _ a =>
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) a)
lemma dim_mono : Monotone dim := by intro i j h; unfold dim; omega
lemma quota_anti : Antitone (p.quota z s) := fun _ _ a =>
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_right p.apos (Nat.sub_le_sub_left a _))
lemma quota_pos (r) : 0 < p.quota z s r :=
  Nat.mul_pos (Nat.pow_pos p.apos) (Nat.mul_pos (Nat.mul_pos s.N_pos (s.B_pos _)) (s.B_pos _))
lemma quota_step {r} (h : r < s.T) : p.quota z s r = p.a*p.quota z s (r+1) := by
  rw [quota,quota,show s.T-r = s.T-(r+1)+1 by omega,pow_succ',mul_assoc]
lemma quota_end : p.quota z s s.T = s.N*s.B z*s.B 1 := by simp [quota,terminals]
lemma width_end : width t s s.T = s.B (t+21) := by
  rw [width,← pow_mul,← s.B_eq,← s.B_add,show 20+(t+1) = t+21 by omega]
lemma cap_end : p.cap t s s.T ≤ s.B (p.K+2+(t+50)) := by
  rw [s.B_add,s.B_eq (p.K+2),pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
end Params

end SumProductProof.Grammar

end

