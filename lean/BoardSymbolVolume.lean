import BoardArrayBudget
import BoardStationaryStack
import BoardPacketVolume

/- Control the geometric loss and the cost of the second axis
from the two alphabet bounds. No bound on the list length or
the number of probe columns is used. -/
set_option autoImplicit false
set_option maxHeartbeats 795000
namespace SymbolVolume
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ProbeLists WordSizes ArrayBudget
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)

omit F in
lemma alphabet (X Y : Type) [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y] :
    log (Fintype.card (X ⊕ Y)) ≤ log 2 + size X + size Y := by
  have h₁ := Fintype.card_pos (α:=X)
  have h₂ := Fintype.card_pos (α:=Y)
  have h : Fintype.card (X ⊕ Y) ≤ 2 * Fintype.card X * Fintype.card Y := by
    rw [Fintype.card_sum]
    nlinarith
  have hl := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_le.mpr h : (Fintype.card (X ⊕ Y):ℝ) ≤ _)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity)] at hl
  simpa only [size,Nat.card_eq_fintype_card] using hl

omit F in
lemma syml : size d.X ≤ (M₀:ℝ)*r := by
  simpa only [size,Nat.card_eq_fintype_card] using d.symbolsL

include s in
lemma symr : size d.Y ≤ (M₀:ℝ)*r*g := by
  simpa only [size,Nat.card_eq_fintype_card,s.size,DyadicPlan.unitSize,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using d.symbolsR

include s in
lemma column : log N + n*(log (Fintype.card (d.X ⊕ d.Y))+log 2) ≤
    vertical M₀ n r N g := by
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [alphabet d.X d.Y,syml d,symr d s]

include s in
lemma overhead : StockBounds.debit d g t ≤ ArrayBudget.debit M₀ n r t := by
  have hg : 0 < g := zero_lt_one.trans_le s.far
  have hδ := s.tilt.pos
  change (dist A (L t) + dist A (L (-t)) - 2) * size (Fin n → d.X) +
    (dist (M t) (T g) + dist (M (-t)) (T g) - 2*g) * size (Fin n → d.Y) ≤ _
  have hx : dist A (L t) + dist A (L (-t)) - 2 ≤ flare := by linarith only [s.tilt.left]
  have hy : dist (M t) (T g) + dist (M (-t)) (T g) - 2*g ≤ flare/g := by
    linarith only [s.tilt.right]
  refine (add_le_add (mul_le_mul_of_nonneg_right hx (Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right hy (Real.log_natCast_nonneg _))).trans ?_
  change flare * size (Fin n → d.X) + flare/g * size (Fin n → d.Y) ≤ _
  rw [power,power]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (syml d) (Nat.cast_nonneg n)) hδ.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (symr d s) (Nat.cast_nonneg n))
      (by positivity : 0 ≤ flare/g))).trans_eq ?_
  unfold ArrayBudget.debit
  field_simp
  ring
include s in
lemma up_pos : 0 ≤ vertical M₀ n r N g := by
  have hg : 0 < g := zero_lt_one.trans_le s.far
  unfold vertical
  exact add_nonneg (Real.log_natCast_nonneg _) (by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity)

include s in
lemma layers : (dist (M t) (T g)*n + StockBounds.debit d g t)*((m:ℝ)+1)+1 < N := by
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (overhead d s)) (by positivity)) le_rfl) s.slots

end
end SymbolVolume
