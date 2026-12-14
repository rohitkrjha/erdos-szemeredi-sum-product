import CrossingProof.ClipRange
import CrossingProof.Replacement

/- Chapter 8. §8.4. Numerical choices in the manuscript. At width w the patch rule uses u = 2w. The two exceptional thresholds are therefore −Lw and 2Hw. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

structure Params where
  a : ℕ
  K : ℕ
  M : ℕ
  apos : 0 < a
  kpos : 0 < K

def patchBits (w : ℕ) := 2*w

namespace Params
variable (p : Params)
def rate := 100*p.a
def q := 100*p.a*(p.K+1)
def damage := 120*p.a*p.K*p.q^p.K
def B := 2*p.damage
def F := 1000*(p.K+1)
def C := p.F*(12*p.K) + 2*p.F + 4
def L := max (100*p.B*(2*p.C+2)) (2*p.M+1)
def H := 4*p.B*p.L
def bits (w : ℕ) := p.F * patchBits w
def low (w : ℕ) (e : ℤ) : ℕ := if 2*e ≤ -(p.L:ℤ)*patchBits w then 1 else 0
def high (w : ℕ) (e : ℤ) : ℕ := if 4*(p.B:ℤ)*p.L*patchBits w ≤ e then 1 else 0
def CanPatch (w : ℕ) := Patch.CanExpand p.K p.M p.L p.H (patchBits w)
def buffer (w : ℕ) := p.K*p.q^p.K + p.B + (p.H+p.M)*patchBits w
def depth (w N : ℕ) := 2*p.L * patchBits w * N

lemma rate_pos : 0 < p.rate := Nat.mul_pos (by decide) p.apos
lemma qpos : 0 < p.q := Nat.mul_pos p.rate_pos (Nat.succ_pos _)
lemma bpos : 0 < p.B := by
  have := p.apos
  have := p.kpos
  have := p.qpos
  unfold B damage
  positivity
lemma ML : 2*p.M < p.L := Nat.lt_of_succ_le (le_max_right ..)
lemma lpos : 0 < p.L := (Nat.zero_le _).trans_lt p.ML
lemma LH : p.L ≤ p.H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.bpos)
lemma largeL : 8*p.B*(p.C+2) ≤ p.L :=
  (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 8 ≤ 100)) (by omega)).trans
    (le_max_left ..)
lemma low_le_one (w : ℕ) (e : ℤ) : p.low w e ≤ 1 := by unfold low; split <;> omega
lemma mild {w : ℕ} {e : ℤ} (h : p.low w e + p.high w e = 0) :
    (-(p.L:ℤ)+p.M) * patchBits w < e ∧ e < (p.H:ℤ)*patchBits w := by
  simp [low,high] at h
  have a : 2*(p.M:ℤ)*patchBits w ≤ (p.L:ℤ)*patchBits w := by
    exact_mod_cast Nat.mul_le_mul_right _ p.ML.le
  exact ⟨by linarith,by unfold H; push_cast; omega⟩

lemma unscaled_low (w : ℕ) (e : ℤ) :
    p.low w e = if e ≤ -(p.L:ℤ)*w then 1 else 0 := by
  unfold low patchBits
  push_cast
  split_ifs <;> first | rfl | exfalso; linarith
lemma unscaled_high (w : ℕ) (e : ℤ) :
    p.high w e = if 2*(p.H:ℤ)*w ≤ e then 1 else 0 := by
  unfold high H patchBits
  push_cast
  split_ifs <;> first | rfl | exfalso; linarith
end Params

end SumProductProof.Grammar

end

