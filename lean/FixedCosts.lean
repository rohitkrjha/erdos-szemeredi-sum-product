import PowerMap

/- Chapter 7. Choose a common crude exponent from one map, its input size, its scalar and the squared norm of the input. It works for every power. -/
set_option autoImplicit false
set_option maxHeartbeats 1780000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

lemma fixed_costs [Fintype X] [Finite Y] (f : X → ℤ) (v : R → X × Y → ℤ) (D : Finset R) (c : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ |c| ≤ exp A ∧ (Fintype.card X:ℝ) ≤ exp A ∧ Arch f A ∧
      ∀ s ∈ D, ∀ x, |(v s x:ℝ)| ≤ exp A := by
  obtain ⟨a,ha⟩ := exp_bound (fun p : ↥D × (X × Y) => (v p.1 p.2:ℝ))
  obtain ⟨b,hb,t⟩ := Arch.exists_rate f
  let A := |a| + b + |c| + (Fintype.card X:ℝ)
  have u : 0 ≤ A := by unfold A; positivity
  have d : A ≤ exp A := by linarith [Real.add_one_le_exp A]
  have h : |a| + b ≤ A := by unfold A; linarith [abs_nonneg c,Nat.cast_nonneg (α:=ℝ) (Fintype.card X)]
  refine ⟨A,u,le_trans ?_ d,le_trans ?_ d,t.mono ?_,fun s hs x => ?_⟩
  · unfold A; linarith [abs_nonneg a,Nat.cast_nonneg (α:=ℝ) (Fintype.card X)]
  · unfold A; linarith [abs_nonneg a,abs_nonneg c]
  · linarith [abs_nonneg a]
  exact (ha (⟨s,hs⟩,x)).trans (Real.exp_le_exp.mpr (by linarith [le_abs_self a]))

lemma cost_pow {u : ℝ} (h : |u| ≤ exp a) (l : ℕ) : |u^l| ≤ exp (a*l) := by
  rw [mul_comm,Real.exp_nat_mul,abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

lemma count_pow [Fintype X] (h : (Fintype.card X:ℝ) ≤ exp a) (l : ℕ) :
    (Fintype.card (Fin l → X):ℝ) ≤ exp (a*l) := by
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,mul_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h _

end Ledger.Lift

end

