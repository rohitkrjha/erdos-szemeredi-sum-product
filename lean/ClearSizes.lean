import RationalValues
import SmallRemainder

/- One common denominator suffices even for two unrelated rational
arrays with integral sum. -/
set_option autoImplicit false
set_option maxHeartbeats 795000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {X S : Type} {e z : X → ℚ} {x y : X → ℤ} {a d b g θ : ℝ}
    {m n : ℕ} {B : Board S X} {D : Finset S} {H : Book S}

lemma Clears.extra (h : Clears e m x) (hn : 0 < n) :
    Clears e (m*n) ((n:ℤ) • x) := by
  refine ⟨mul_pos h.1 hn,fun i => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,h.2]
  ring

lemma Clears.integral (hx : Clears e m x) (hy : Clears z m y)
    (h : ∀ i, ∃ t : ℤ, (e+z) i = t) :
    ∃ u : X → ℤ, (m:ℤ) • u = x+y := by
  choose u hu using h
  refine ⟨u,funext fun i => Int.cast_injective (α:=ℚ) ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Int.cast_mul,Int.cast_add,
    Int.cast_natCast,hx.2,hy.2,← hu,mul_add]

lemma Clears.size [Fintype X] (hx : Clears e m x) (he : ∀ i, |(e i:ℝ)| ≤ exp a)
    (hc : (Fintype.card X:ℝ) ≤ exp (2*d)) :
    Arch x (log m + (a+d)) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr hx.1
  have hv (i : X) : |(x i:ℝ)| ≤ m*exp a := by
    have ht := congrArg (Rat.cast : ℚ → ℝ) (hx.2 i)
    push_cast at ht
    rw [ht,abs_mul,abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left (he i) hm.le
  rw [Arch,weight_eq]
  refine le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (sq_le_sq.mpr ((hv i).trans (le_abs_self _))))) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (le_of_eq ?_)
  rw [show 2*(log m+(a+d)) = 2*d + ((log m+a)+(log m+a)) by ring,
    Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log hm,sq]


end
end Ledger
