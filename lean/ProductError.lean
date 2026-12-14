import LocalRounding

/- Chapter 7. A telescoping bound uniform over all possible local inputs. The loss in the exponent is independent of the chosen accuracy. -/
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

lemma add_slack {x y r : ℝ} (a : |x| ≤ exp r) (b : |y| ≤ exp r) : |x+y| ≤ exp (r+1) := by
  rw [Real.exp_add]
  refine (abs_add_le ..).trans ((add_le_add a b).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le]

lemma bound_prod {u : S → ℝ} {A : ℝ} (h : ∀ s ∈ D, |u s| ≤ exp A) :
    |∏ s ∈ D, u s| ≤ exp (D.card*A) := by
  rw [Finset.abs_prod,Real.exp_nat_mul,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) h

lemma prod_error {u v : S → ℝ} {r t : ℝ} (hr : 0 ≤ r)
    (hu : ∀ s ∈ D, |u s| ≤ exp r) (hv : ∀ s ∈ D, |v s| ≤ exp r)
    (he : ∀ s ∈ D, |u s - v s| ≤ exp t) :
    |(∏ s ∈ D, u s) - ∏ s ∈ D, v s| ≤ exp (D.card*(r+1)+t) := by
  induction D using Finset.induction_on with
  | empty => simp [Real.exp_nonneg]
  | @insert a K hk ih =>
    have f := Finset.subset_insert a K
    have g := Finset.mem_insert_self a K
    have q := ih (fun _ h => hu _ (f h)) (fun _ h => hv _ (f h)) (fun _ h => he _ (f h))
    rw [Finset.prod_insert hk,Finset.prod_insert hk,Finset.card_insert_of_notMem hk,Nat.cast_add,
      Nat.cast_one,show ((K.card:ℝ)+1)*(r+1)+t = (r + (K.card*(r+1)+t))+1 by ring]
    rw [show u a * (∏ s ∈ K, u s) - v a * (∏ s ∈ K, v s) =
      u a * ((∏ s ∈ K, u s) - ∏ s ∈ K, v s) + (u a - v a) * ∏ s ∈ K, v s by ring]
    apply add_slack
    · rw [abs_mul,Real.exp_add]
      exact mul_le_mul (hu _ g) q (abs_nonneg _) (Real.exp_pos _).le
    rw [abs_mul]
    refine (mul_le_mul (he _ g) (bound_prod (D:=K) (u:=v) fun s h => hv _ (f h))
      (abs_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith [Nat.cast_nonneg (α:=ℝ) K.card]

end Ledger.Lift

end

