import CommonTrace

/- Chapter 7. Work with a fixed modulus and track the absolute error separately until the last rounding step. -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]

def Near (a : ℕ) (t u v : ℝ) := ∃ z : ℤ, |u - v - box a*z| ≤ exp t

lemma Near.weaken {u : ℝ} (h : Near a t u v) (e : t ≤ s) : Near a s u v := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z,hz.trans (Real.exp_le_exp.mpr e)⟩

lemma Near.close {u : ℝ} (h : Near a t u v) (e : t ≤ -(m:ℝ)) (k : m ≤ a) : Close m u v := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨j,hj⟩ := increase k
  refine ⟨j*z,?_⟩
  rw [Int.cast_mul,← mul_assoc,← hj]
  refine hz.trans ?_
  rw [← expo,← Real.exp_neg,Real.exp_le_exp]
  exact e.trans (neg_le_neg (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (by linarith [Real.log_two_lt_d9])))

lemma Near.sum [Fintype I] {f h : I → ℝ} (hi : Terms I r)
    (e : ∀ i, Near a t (f i) (h i)) :
    Near a (r+t) (∑ i, f i) (∑ i, h i) := by
  unfold Near at e
  choose z hz using e
  refine ⟨∑ i, z i,?_⟩
  rw [Int.cast_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hz i).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.exp_add]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le

lemma Near.adjust {u α β : ℝ} (h : Near a t u v)
    (e : Near a t α u) (m : t+1 ≤ β) : Near a β α v := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := e
  refine ⟨j+i,?_⟩
  rw [Int.cast_add,show α-v-box a*((j:ℝ)+i) =
    (α-u-box a*j)+(u-v-box a*i) by ring]
  exact (add_slack hj hi).trans (Real.exp_le_exp.mpr m)

end Ledger.Lift

end

