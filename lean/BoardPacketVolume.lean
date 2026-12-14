import BoardDecodedAction
import BoardWordSizes
import BoardCornerBound
import BoardSelectedPosition

/- The format of the tested word is fixed before the residue
prime is sampled. Both enlarged formats are polynomial in it. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace PacketVolume
noncomputable section
open Classical Ledger
open Real (log exp)

open ProbeLists DecodedAction WordSizes
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)

abbrev Rect := CornerBound.Box (Fin n) (Fin N) (Fin d.d) w.B w.V
abbrev Trial (m : ℕ) :=
  SelectedPosition.Trial (Input d) (Column d) (Output d) (Tag N b) d.W d.U m

lemma left : Fintype.card w.B ≤ Fintype.card w.V := by
  obtain ⟨x⟩ := d.inhX
  have hs := (Matrix.rank_mul_le_left w.π (w.F x)).trans (Matrix.rank_le_card_width _)
  rwa [w.pre,Matrix.rank_one] at hs

lemma power_le : Nat.card (DecodedAction.Small d w) ≤ Nat.card (Wide d w) := by
  rw [DecodedAction.Small,Wide,Nat.card_fun,Nat.card_fun]
  exact Nat.pow_le_pow_left (by simpa only [Nat.card_eq_fintype_card] using left d w) _

lemma ordered : size (DecodedAction.Small d w) ≤ size (Wide d w) :=
  Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (power_le d w))

lemma aspect : size (Wide d w) ≤ size (DecodedAction.Small d w) + n*(a:ℝ) := by
  have ha := w.aspect
  have hp : 0 < a := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le ha)
  have hq := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_le.mpr ha : (Fintype.card w.V:ℝ) ≤ _)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')] at hq
  have hr : log a ≤ a := by
    linarith only [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hp)]
  rw [DecodedAction.Small,Wide,power,power,size,size,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans
    (by linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n : (0:ℝ) ≤ n)])

def panel := Nat.card (Column d) * (N * Nat.card (Column d))

lemma card_rect : Nat.card (Rect d w) =
    panel d * (Nat.card (DecodedAction.Small d w) * Nat.card (Wide d w)) := by
  unfold Rect CornerBound.Box panel Column DecodedAction.Small Wide
  simp only [Nat.card_prod,Nat.card_fin]
  ring
lemma polynomial {e m : ℕ}
    (he : Fintype.card w.V ≤ p^e) (hc : panel d ≤ p) (hs : Nat.card (Trial d m) ≤ p) :
    Nat.card (Rect d w) ≤ p^(1+e*n*2) ∧
    Nat.card (Trial d m) * Nat.card (DecodedAction.Small d w)^2 ≤ p^(1+e*n*2) := by
  have hx : Nat.card (Wide d w) ≤ p^(e*n) := by
    rw [Wide,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,pow_mul]
    exact Nat.pow_le_pow_left he n
  have hy := (power_le d w).trans hx
  rw [card_rect,pow_add,pow_one,pow_mul,sq,sq]
  exact ⟨Nat.mul_le_mul hc (Nat.mul_le_mul hy hx),Nat.mul_le_mul hs (Nat.mul_le_mul hy hy)⟩

end
end PacketVolume
