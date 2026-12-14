import BoardPositionBonus
import BoardWordComparison

/- The cost of an ordered word plus the four-site label, less
the cost of copying the position. The square-root error is uniform
in the dimensions of the original data. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
namespace IdealPrice
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ListArrays SelectedPosition DenseOffsets
open Real (sqrt)
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}

def price (g _t u : ℝ) := (dist A (T g)+flare/20)*u - 12*√u - 3*log 2

lemma estimate (ha : Advantage g t) (ht : 0 ≤ t) (hu : t ≤ 1) (m : ℕ) (C : Code (m+1)) :
    price g t (log (↑m+1)) + fee t * (log 2+log (↑m+1)) ≤
      width (sites g t)*log (↑m+1) + width (tri t)*log C.J.card := by
  have hx := C.large
  rw [Nat.cast_add,Nat.cast_one] at hx
  have hw := charges.positive (tri t)
  have hlog : 0 ≤ log (↑m+1) := Real.log_nonneg (by simp)
  unfold price
  linarith only [mul_le_mul_of_nonneg_right ha.saving hlog,
    mul_le_mul_of_nonneg_left hx hw,
    mul_le_mul_of_nonneg_right (cheap ht hu).2 (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)),
    mul_le_mul_of_nonneg_right ((cheap ht hu).1.trans (cheap ht hu).2) (Real.sqrt_nonneg (log (↑m+1)))]
variable [Finite X] [Finite D] [Finite Y] [Finite Q] [Finite U] [Finite W] [Nonempty U]

lemma lower (ha : Advantage g t) (ht : 0 ≤ t) (hu : t ≤ 1)
    (R : Index X D Y Q W U → ℚ) (I : Index X D Y Q W W → ℚ)
    {c d : ℝ} (hr : ↑c ≤ charges.qval (layout g t X D Y Q W U) R)
    (hi : ↑d ≤ charges.qval (layout g t X D Y Q W W) I) (m : ℕ) :
    ↑(m*c+d+price g t (log (↑m+1))) ≤
      charges.qval (record g t X D Y Q W U m) (ideal R I m) := by
  obtain ⟨C⟩ := exists_code (Nat.succ_pos m)
  obtain ⟨r⟩ := ‹Nonempty U›
  have hs := PositionBonus.bonus (g:=g) (t:=t) R I C r
  have hv₀ := nsmul_le_nsmul_right hr m
  rw [← WithBot.coe_nsmul,nsmul_eq_mul] at hv₀
  have hv := (add_le_add (add_le_add le_rfl (add_le_add hi hv₀)) le_rfl).trans hs
  apply WithBot.le_of_add_le_add_right (z:=↑(fee t * (log 2+log (↑m+1)))) WithBot.coe_ne_bot
  refine le_trans ?_ hv
  simp only [← WithBot.coe_add,WithBot.coe_le_coe]
  linarith only [estimate ha ht hu m C]

end
end IdealPrice
