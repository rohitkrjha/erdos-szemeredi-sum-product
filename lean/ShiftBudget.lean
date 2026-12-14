import PowerSeparation

/- Chapter 7. A common shift of the power basis gives exponentially accurate principal rounding with arbitrarily slow exponential growth at every other coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

lemma fixed_loss {δ : ℝ} (h : 0 < δ) (C : ℝ) :
    ∀ᶠ l : ℕ in atTop, C ≤ δ*l := by
  obtain ⟨N,hN⟩ := exists_nat_gt (C/δ)
  filter_upwards [eventually_ge_atTop N] with l hl
  rw [mul_comm]
  exact (div_le_iff₀ h).mp (hN.le.trans (Nat.cast_le.mpr hl))

lemma columns (d : ℕ) : ∃ K : ℝ, ∀ (i : Fin (d+1)) (m : ℕ) (a : ℝ),
    |pt d i| ≤ exp a → ∑ j, |basis m j i| ≤ exp (m*a+K) := by
  let f (i : Fin (d+1)) := ∑ j : Fin (d+1), |pt d i ^ j.val|
  obtain ⟨K,hK⟩ := (Set.finite_range f).bddAbove
  refine ⟨K,fun i m a h => ?_⟩
  simp only [basis,abs_mul,← Finset.mul_sum,abs_pow,Real.exp_add,Real.exp_nat_mul]
  apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h _) _ (by positivity) (by positivity)
  simp only [← abs_pow]
  exact (hK (Set.mem_range_self i)).trans (by linarith [Real.add_one_le_exp K])

def Errors (d l m : ℕ) (B δ : ℝ) : Prop :=
  (∑ j : Fin (d+1), |basis m j 0|) ≤ exp (-B*l) ∧
    ∀ i : Fin (d+1), ∑ j, |basis m j i| ≤ exp (δ*l)

theorem shifts (B δ : ℝ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∀ᶠ l : ℕ in atTop, ∃ m, Errors d l m B δ := by
  obtain ⟨d,r,a,b,hr,ha,hb,ha',hb',u,v⟩ := rate_points B δ hδ
  obtain ⟨K,k⟩ := columns d
  refine ⟨d,?_⟩
  filter_upwards [fixed_loss (by norm_num : (0:ℝ) < 1) K, fixed_loss (half_pos hδ) (b+K)]
    with l hl ht
  let m := ⌈r*l⌉₊
  have q : r*l ≤ (m:ℝ) := Nat.le_ceil _
  have t : (m:ℝ) < r*l+1 := Nat.ceil_lt_add_one (by positivity)
  refine ⟨m,(k 0 m _ u).trans (Real.exp_le_exp.mpr ?_),
    fun i => (k i m _ (v i)).trans (Real.exp_le_exp.mpr ?_)⟩
  · linarith only [hl, mul_le_mul_of_nonneg_right q ha.le,
      mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α:=ℝ) l)]
  linarith only [ht,mul_le_mul_of_nonneg_right t.le hb.le,
    mul_le_mul_of_nonneg_right hb' (Nat.cast_nonneg (α:=ℝ) l)]

end Ledger.Lift

end

