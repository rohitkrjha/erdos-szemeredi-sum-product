import ProductError

/- Chapter 7. Keep one bound for both the original and the rounded maps, while retaining the full rate of accuracy for their difference. -/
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

def intMap (v : S → X → ℤ) (D : Finset S) (x : X) : ℤ := ∏ s ∈ D, v s x

def rate (D : Finset S) (A : ℝ) := D.card*(A+2)

lemma map_bound {v : S → X → ℤ} {A : ℝ} (hu : ∀ s ∈ D, ∀ x, |(v s x:ℝ)| ≤ exp (A*l))
    (x : X) : |(intMap v D x:ℝ)| ≤ exp (rate D A * l) := by
  rw [intMap,Int.cast_prod]
  refine (bound_prod (D:=D) (u:=fun s => (v s x:ℝ)) (fun s hs => hu s hs x)).trans
    (Real.exp_le_exp.mpr ?_)
  unfold rate
  linarith only [show 0 ≤ (D.card:ℝ)*l by positivity]

lemma map_close {v : S → X → ℤ} {a : S → X → Coef d} {A : ℝ}
    (h : ∀ s x, Good m l B δ (v s x) (a s x))
    (hu : ∀ s ∈ D, ∀ x, |(v s x:ℝ)| ≤ exp (A*l))
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 < l) (x : X) :
    |(intMap v D x:ℝ) - realMap a m D 0 x| ≤ exp (rate D A * l - B*l) ∧
    |realMap a m D 0 x| ≤ exp (rate D A * l) := by
  let f (s : S) := evalZ m (a s x) 0
  have c (s) (hs : s ∈ D) : |f s| ≤ exp (A*l+1) := by
    rw [← sub_add_cancel (f s) (v s x:ℝ)]
    exact add_slack ((h _ _).1.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith : -B ≤ A) (Nat.cast_nonneg _)))) (hu _ hs x)
  have w : 0 ≤ (D.card:ℝ) := by positivity
  have z := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ l by exact_mod_cast hl) w
  constructor
  · rw [intMap,Int.cast_prod]
    refine (prod_error (u:=fun s => (v s x:ℝ)) (by positivity : 0 ≤ A*l+1)
      (fun s hs => (hu s hs x).trans (Real.exp_le_exp.mpr (by linarith))) c
      (t:=-B*l) (fun s _ => ?_)).trans (Real.exp_le_exp.mpr ?_)
    · rw [abs_sub_comm]; exact (h s x).1
    unfold rate
    linarith
  refine (bound_prod c).trans (Real.exp_le_exp.mpr ?_)
  unfold rate
  linarith

end Ledger.Lift

end

