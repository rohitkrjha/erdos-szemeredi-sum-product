import MapError

/- Chapter 7. Contract a real kernel against an integer input. Only the crude bounds for the original map and the principal error use the input dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 1640000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {S X Y J : Type} {P : Board S X} {Q : Board S Y} {D : Finset S}
    {m l : ℕ} {B δ : ℝ}

variable [Fintype X]

def act (f : X → ℤ) (u : X × Y → ℝ) (y : Y) := ∑ x, (f x:ℝ) * u (x,y)

lemma act_sub (f : X → ℤ) (u v : X × Y → ℝ) (y : Y) :
    act f (u-v) y = act f u y - act f v y := by
  simp only [act,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

lemma arch_entry {f : X → ℤ} {r : ℝ} (h : Arch f r) (x : X) : |(f x:ℝ)| ≤ exp r := by
  rw [← abs_of_pos (Real.exp_pos r),← sq_le_sq]
  have e : (f x:ℝ)^2 ≤ weight f := by
    rw [weight_eq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (f i:ℝ)) (Finset.mem_univ x)
  refine e.trans (h.trans ?_)
  rw [two_mul,Real.exp_add,sq]

lemma act_bound {f : X → ℤ} {u : X × Y → ℝ} {r c t : ℝ} (h : Arch f r)
    (hc : (Fintype.card X:ℝ) ≤ exp c) (hv : ∀ z, |u z| ≤ exp t) (y : Y) :
    |act f u y| ≤ exp (c+r+t) := by
  rw [Real.exp_add,Real.exp_add,mul_assoc]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => exp r * exp t) fun x _ => ?_).trans ?_
  · rw [abs_mul]
    exact mul_le_mul (arch_entry h x) (hv _) (abs_nonneg _) (Real.exp_pos _).le
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma act_signed {f : X → ℤ} {u v : X × Y → ℝ} {r c t : ℝ} (h : Arch f r)
    (hc : (Fintype.card X:ℝ) ≤ exp c) (hv : ∀ z, |u z - v z| ≤ exp t) (y : Y) :
    |act f u y - act f v y| ≤ exp (c+r+t) := by
  rw [← act_sub]
  exact act_bound h hc hv y

end Ledger.Lift

end

