import BoardLocalStack
import BoardDiscrepancyBound

/- Compare the prices of the ideal and tested words. The
horizontal rank gain pays for the errors. The position bonus
then exceeds the remaining expenses. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
namespace TestBalance
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ProbeLists WordComparison WordSizes DecodedAction
open ArrayBudget LocalStack
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)
variable (u : Data d g t m)

include s in
lemma covers :
    ErrorCost.budget d w g t + (m*u.q + buffer g t ζ) + tax g t +
      width (pads g t)*log (↑m+1) ≤
        ((↑m+1)*u.q+buffer g t ζ)+send g (Wide d w) m := by
  have hv := mul_le_mul_of_nonneg_right (Placement.upper s.far s.nonneg)
    (Real.log_nonneg (show (1:ℝ) ≤ ↑m+1 by simp))
  rw [ErrorCost.budget,send]
  unfold size
  linarith only [u.lower,s.cancel,hv]

lemma positive (hz : 0 < ζ) :
    0 ≤ ((↑m+1)*u.q+buffer g t ζ)+send g (Wide d w) m+tax g t := by
  have hw := tax_pos g t
  have hb := buffer_pos hz g t
  have hq := u.qpos
  have hl : 0 ≤ log (↑m+1) := Real.log_nonneg (by simp)
  have hc := Real.log_natCast_nonneg (Nat.card (Wide d w))
  have ht := dist_nonneg (x:=A) (y:=T g)
  unfold send
  positivity

include s in
lemma exceeds :
    ((↑m+1)*u.q+buffer g t ζ)+send g (Wide d w) m+tax g t + tax g t + 1 <
      charges.real (arena d g t m) (goal d u.i m) +
        dist A (T g)*log (Nat.card (DecodedAction.Small d w)) := by
  have hq := u.ideal
  rw [charges.qreal_int] at hq
  have hv := mul_le_mul_of_nonneg_left (PacketVolume.aspect d w)
    (dist_nonneg (x:=A) (y:=T g))
  unfold size at hv
  unfold IdealPrice.price at hq
  unfold send
  linarith only [u.upper,s.win,hq,hv]

end
end TestBalance
