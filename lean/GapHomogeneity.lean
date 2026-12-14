import BalancedDistances

/- Extension of the doubling identity to arbitrary real factors. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Balanced
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}
variable {a b z : XY}

variable (h : Balanced p L V k)
include h

lemma triangular (a b : XY) : p.gap (a+b) 0 ≤ p.gap a 0 + p.gap b 0 := by
  apply (p.gap_triangle _ b _).trans
  have e := h.translate a 0 b
  rw [zero_add] at e
  rw [e]

lemma segment (a : XY) (ht : 0 ≤ t) (he : t ≤ 1) :
    p.gap (t • a) 0 ≤ t * p.gap a 0 := by
  let F (r : ℝ) := p.gap (r • a) 0
  have l : F 0 ≤ 0 := by simp [F]
  have r : F 1 ≤ p.gap a 0 := by simp [F]
  have u (r : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1) :
      F r ≤ abs (|a.1| * L + |a.2| * V) := by
    have b := h.upper (r*a.1) 0 (r*a.2) 0
    rw [sub_zero,sub_zero,abs_mul,abs_mul,abs_of_nonneg hr,mul_assoc,mul_assoc,← mul_add] at b
    exact b.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) hr).trans
      (mul_le_of_le_one_left (abs_nonneg _) hs))
  have mid (x y : ℝ) (_ : 0 ≤ x) (_ : x ≤ y) (_ : y ≤ 1) :
      F ((x+y)/2) ≤ (F x + F y)/2 := by
    have v := (h.middle (x • a) (y • a)).joint (p.same_mid 0)
    rwa [← add_smul,smul_smul,show (1/2:ℝ)*(x+y) = (x+y)/2 by ring] at v
  simpa only [mul_zero,zero_add] using convex_interval le_rfl (p.gap_pos _ _) l r u mid ht he

lemma piece (a : XY) (ht : 0 ≤ t) (he : t ≤ 1) :
    p.gap (t • a) 0 = t * p.gap a 0 := by
  apply le_antisymm (h.segment _ ht he)
  have e := h.triangular (t • a) ((1-t) • a)
  rw [← add_smul,show t+(1-t) = 1 by ring,one_smul] at e
  linarith only [e,h.segment a (sub_nonneg.mpr he) (sub_le_self 1 ht)]

lemma positive (a : XY) (ht : 0 ≤ t) :
    p.gap (t • a) 0 = t * p.gap a 0 := by
  rcases le_or_gt t 1 with e|e
  · exact h.piece a ht e
  have b := zero_lt_one.trans e
  have u := h.piece (t • a) (inv_pos.mpr b).le (inv_le_one_of_one_le₀ e.le)
  rw [inv_smul_smul₀ b.ne'] at u
  rw [u,mul_inv_cancel_left₀ b.ne']


end
end Ledger.Balanced
