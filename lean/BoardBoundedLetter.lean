import BoardMarkedLift
import BoardWordSizes
import BoardAdjustedProbe

/- An integral marked word can be charged to the price of the
next stack with a constant additive loss. All word lengths up to m
use a common separation and a common minimum height. -/
set_option autoImplicit false
set_option maxHeartbeats 990000
namespace BoundedLetter
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement MarkedWords ProbeLists IntegralCombination
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {g t : ℝ} {m j : ℕ}
def gap (m : ℕ) (ζ : ℝ) := 1 + 4*m*(ζ+2)/ζ
omit F in
lemma gap_ge (m : ℕ) (hz : 0 < ζ) : 1 ≤ gap m ζ := by
  unfold gap
  exact le_add_of_nonneg_right (by positivity)

omit F in
lemma prior (i : Fin N) (hz : 0 < ζ) (hm : 0 < m) (hs : gap m ζ ≤ Λ)
    (j : Fin N) (hj : j < i) :
    (ζ+2)*d.H j ≤ ζ*d.H i/(4*m) := by
  rw [le_div_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hs (d.positive j).le
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (d.sep j i hj)) hz.le
  unfold gap at h₂
  field_simp at h₂
  nlinarith [mul_pos hz (d.positive j)]

def mark (g t : ℝ) (m : ℕ) := marked (M t) (disp d g t) m
def focal (i : Fin N) (m : ℕ) := word (old d i.val) (target d i) m

lemma support : (mark d g t j).supp ⊆ sites g t :=
  MarkedWords.support mmem ListArrays.support
lemma bound (i : Fin N) (hn : 0 < n) (hz : 0 < ζ)
    (hj : 0 < j) (hm : j ≤ m) (hs : gap m ζ ≤ Λ)
    (hv : WordSizes.threshold b N n m ζ ≤ v) {P : ℝ}
    (hp : charges.qval (disp d g t) (Int.cast ∘ old d (i.val+1)) ≤ ↑P) :
    charges.qval (mark d g t j) (Int.cast ∘ focal d i j) ≤
      ↑(j*P + charges.extra (sites g t) ζ) := by
  obtain ⟨e,f,hf,hf',hm'⟩ := d.factors i
  obtain ⟨c⟩ := exists_coeff hf e
  have h₀ := d.positive i
  have hu := hj.trans_le hm
  obtain ⟨hc,hh,hw⟩ := WordSizes.high d hz i hv
  have hd : (denom f e:ℚ) ≠ 0 := (Nat.cast_pos.mpr (denom_pos hf e)).ne'
  refine MarkedLift.bound (ProbeLift.choice d i g t c.a) mmem ListArrays.support hp
    (ProbeLift.integral d i c hf') (inv_ne_zero hd) (δ:=ζ*d.H i/(4*m)) (by positivity)
    hz hh ?_ (hw _ hj hm) (ProbeSizes.earlier d i hn hz.le (prior d i hz hu hs))
    (AdjustedProbe.rescale d i hn hf hm') (AdjustedProbe.coarse d i hn hz hc c)
  have h : (j:ℝ) ≤ m := by exact_mod_cast hm
  refine (mul_le_mul_of_nonneg_right h (show 0 ≤ ζ*d.H i / (4*m) by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end
end BoundedLetter
