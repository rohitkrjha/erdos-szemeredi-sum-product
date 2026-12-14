import Ledger

/- Squared Euclidean size and elementary bounds for products and sums of arrays. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {X Y I : Type} {f : X → ℤ} {g : Y → ℤ} {a b : ℝ}

def weight (f : X → ℤ) : ℝ := ∑ᶠ x, (f x : ℝ)^2
def Arch (f : X → ℤ) (r : ℝ) := weight f ≤ exp (2*r)

lemma weight_eq [Fintype X] (f : X → ℤ) :
    weight f = ∑ x, (f x : ℝ)^2 := finsum_eq_sum_of_fintype _

lemma weight_nn (f : X → ℤ) : 0 ≤ weight f := finsum_nonneg (fun _ => sq_nonneg _)

lemma Arch.mono (h : Arch f a) (he : a ≤ b) : Arch f b :=
  le_trans h (Real.exp_le_exp.mpr (by linarith))

lemma Arch.exists_rate (f : X → ℤ) : ∃ r : ℝ, 0 ≤ r ∧ Arch f r := by
  refine ⟨weight f,weight_nn _,?_⟩
  exact le_trans (by linarith [weight_nn f] : weight f ≤ 2*weight f + 1)
    (Real.add_one_le_exp _)

lemma weight_tmul [Finite X] [Finite Y] (f : X → ℤ) (g : Y → ℤ) :
    weight (tmul f g) = weight f * weight g := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  simp only [weight_eq,Fintype.sum_prod_type,tmul_apply,Int.cast_mul,mul_pow,Finset.sum_mul_sum]

lemma weight_tpow [Finite X] (f : X → ℤ) (n : ℕ) :
    weight (tpow f n) = weight f ^ n := by
  let _ := Fintype.ofFinite X
  have he : weight f ^ n = ∏ _ : Fin n, ∑ x, (f x:ℝ)^2 := by simp [weight_eq]
  rw [he,weight_eq]
  rw [Fintype.prod_sum (κ:=fun _ : Fin n => X) (fun _ x => (f x:ℝ)^2)]
  simp only [tpow_apply,Int.cast_prod,Finset.prod_pow]

lemma Arch.tmul [Finite X] [Finite Y] (h : Arch f a) (k : Arch g b) :
    Arch (tmul f g) (a+b) := by
  rw [Arch,weight_tmul,mul_add,Real.exp_add]
  exact mul_le_mul h k (weight_nn _) (Real.exp_pos _).le

lemma Arch.tpow [Finite X] (h : Arch f a) (n : ℕ) : Arch (tpow f n) (n*a) := by
  rw [Arch,weight_tpow,mul_left_comm,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (weight_nn _) h _

lemma weight_neg (f : X → ℤ) : weight (-f) = weight f := by
  simp [weight]

lemma weight_scale (f : X → ℤ) (c : ℤ) : weight (c • f) = (c:ℝ)^2 * weight f := by
  simp only [weight,Pi.smul_apply,smul_eq_mul,Int.cast_mul,mul_pow,mul_finsum]

lemma Arch.neg (h : Arch f a) : Arch (-f) a := by rw [Arch,weight_neg]; exact h

lemma Arch.zero (a : ℝ) : Arch (0 : X → ℤ) a := by
  simp [Arch,weight,(Real.exp_pos _).le]

lemma Arch.sum [Finite X] {J : Finset I} {v : I → X → ℤ}
    (h : ∀ i ∈ J, Arch (v i) a) (hj : (J.card:ℝ) ≤ exp b) :
    Arch (∑ i ∈ J, v i) (a+b) := by
  let _ := Fintype.ofFinite X
  have he (x : X) : ((∑ i ∈ J, v i) x : ℝ)^2 ≤
      J.card * ∑ i ∈ J, (v i x:ℝ)^2 := by
    simpa only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_apply,
      Int.cast_sum] using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) (fun i => (v i x:ℝ))
  rw [Arch,weight_eq]
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) fun x _ => he x)
  rw [← Finset.mul_sum,Finset.sum_comm,mul_add,Real.exp_add,two_mul b,Real.exp_add,← sq]
  have hJ := Finset.sum_le_card_nsmul J (fun i => ∑ x, (v i x : ℝ)^2) (exp (2*a))
    (by intro i hi; rw [← weight_eq]; exact h i hi)
  rw [nsmul_eq_mul] at hJ
  exact (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _)).trans
    (by
      rw [← mul_assoc,← sq,mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
        (Real.exp_pos _).le)

end
end Ledger
