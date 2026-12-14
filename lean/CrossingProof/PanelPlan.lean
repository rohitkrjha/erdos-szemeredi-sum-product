import CrossingProof.PanelBudget
import CrossingProof.ProfileData

/- Chapter 8. §8.4. It suffices to check the label cost at the largest panel, charge and dimension bounds, and the depth at the largest width and starting volume. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

variable (p : Params) (m z t : ℕ) (s : Scale)

structure Plan (e : ℕ) : Prop where
  shrink : p.a = 2^(m+20000)
  reserve : 4*p.a*p.K ≤ s.B 1
  initial : s.B m * 2^(s.B t) ≤ 2^(s.B (t+1))
  basic : 12*p.K ≤ s.B (t+1)
  buffer : p.buffer (width t s s.T) ≤ s.B (t+50)
  depth : p.depth (width t s s.T) (p.quota z s 0) ≤ s.D
  labels : overhead p.K e (area m s s.T) (p.cap t s s.T) (dim s.T) ≤ 2^(s.B (t+1))
  patch : ∀ w, s.B (t+1) ≤ w → p.CanPatch w
  dimensions : dim s.T ≤ s.B 1
  final_width : (p.K+1)*width t s s.T+3 ≤ s.B (t+22)
  final_cap : p.cap t s s.T ≤ 2^(s.B 1)

namespace Plan
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π

lemma quota_drop {r : ℕ} (hr : r < s.T) : p.quota z s (r+1) < p.quota z s r := by
  rw [quota_step p z s hr]
  have ha : 1 < p.a := by rw [π.shrink]; exact Nat.one_lt_two_pow (by omega)
  exact lt_mul_of_one_lt_left (p.quota_pos z s _) ha

lemma quota_start : terminals z s * s.B m ≤ p.quota z s 0 := by
  rw [quota,Nat.sub_zero,π.shrink,← pow_mul,← s.B_eq,mul_left_comm,← s.B_add]
  exact Nat.mul_le_mul_left _ (s.B_mono (by omega))

lemma terminals_le_quota (r) : 4*p.a*p.K*terminals z s ≤ p.quota z s r := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ π.reserve).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos p.apos))
lemma basic_width (r) : 12*p.K ≤ width t s r := π.basic.trans (start_width t s r)
lemma buffer_le_cap {r} (h : r ≤ s.T) : p.buffer (width t s r) ≤ p.cap t s r := by
  have a : s.B (t+50) ≤ p.cap t s r := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  apply le_trans _ (π.buffer.trans a)
  unfold Params.buffer patchBits
  gcongr
  exact width_mono _ _ h

lemma labels_ok {r d} (hr : r ≤ s.T) (hd : d ≤ dim r) :
    overhead p.K e (area m s r) (p.cap t s r) d ≤ 2^(width t s r) :=
  (overhead_mono (area_mono _ _ hr) (p.cap_mono _ _ hr) (hd.trans (dim_mono hr))).trans
    (π.labels.trans (Nat.pow_le_pow_right (by decide) (start_width t s r)))

lemma depth_ok {r} (h : r ≤ s.T) : p.depth (width t s r) (p.quota z s r) ≤ s.D := by
  apply le_trans _ π.depth
  unfold Params.depth patchBits
  gcongr
  · exact width_mono _ _ h
  · exact p.quota_anti _ _ (Nat.zero_le r)
end Plan

end SumProductProof.Grammar.Params

end

