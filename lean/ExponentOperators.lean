import GradedRetraction

/- Extension from a family of monomials. We use the same
operation for the digit splitting and the triangular step. -/
set_option autoImplicit false
set_option maxHeartbeats 910000
namespace ExponentOperators
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction
open Finsupp (weight)

variable {α β γ K : Type} [Field K] {w : α → ℕ} {v : β → ℕ} {d : ℕ}
  {f : MvPolynomial α K}

def op (b : (α →₀ ℕ) → MvPolynomial β K) :
    MvPolynomial α K →ₗ[K] MvPolynomial β K :=
  (Finsupp.linearCombination K b).comp
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma monomials (f : MvPolynomial α K) :
    f = ∑ x ∈ f.support, f.coeff x • mon K x := by
  conv_lhs => rw [as_sum f]
  exact sum_congr rfl (fun x _ => by rw [mon,smul_eq_C_mul,C_mul_monomial,mul_one])

lemma mon_zero (α K : Type) [Field K] : mon K (0 : α →₀ ℕ) = 1 := rfl

lemma mon_sum (K : Type) [Field K] (x y : α →₀ ℕ) :
    mon K (x+y) = mon K x * mon K y := by simp [mon]

lemma mon_step (K : Type) [Field K] (x : α →₀ ℕ) (i : α) :
    mon K (x + Finsupp.single i 1) = X i * mon K x := by
  rw [mon,monomial_add_single,pow_one,mul_comm]; rfl

lemma on_mon (b : (α →₀ ℕ) → MvPolynomial β K) (x : α →₀ ℕ) :
    op b (mon K x) = b x := by
  change Finsupp.linearCombination K b (Finsupp.single x 1) = b x
  simp

lemma grading {b : (α →₀ ℕ) → MvPolynomial β K}
    (h : ∀ x, Layer v (weight w x) (b x)) (hf : Layer w d f) :
    Layer v d (op b f) := by
  rw [monomials f,map_sum]
  apply sum_at
  intro x hx
  rw [map_smul,on_mon,← hf _ hx]
  exact smul_at (h x) _

lemma op_grade {L : MvPolynomial α K →ₗ[K] MvPolynomial β K}
    (hl : ∀ x, Layer v (weight w x) (L (mon K x))) (hf : Layer w d f) :
    Layer v d (L f) := by
  rw [monomials f,map_sum]
  apply sum_at
  intro x hx
  rw [map_smul,← hf _ hx]
  exact smul_at (hl x) _

lemma extend_layer {L : MvPolynomial α K →ₗ[K] MvPolynomial β K}
    {F : MvPolynomial α K} {G : MvPolynomial β K} (hf : Layer w d f)
    (h : ∀ x, weight w x = d → L (F * mon K x) = G * L (mon K x)) :
    L (F * f) = G * L f := by
  rw [monomials f,mul_sum,map_sum,map_sum,mul_sum]
  exact sum_congr rfl fun x hx => by rw [mul_smul_comm,map_smul,map_smul,
    h x (hf _ hx),mul_smul_comm]

lemma extend_all {L : MvPolynomial α K →ₗ[K] MvPolynomial β K}
    {F : MvPolynomial α K} {G : MvPolynomial β K}
    (h : ∀ x, L (F * mon K x) = G * L (mon K x)) (f : MvPolynomial α K) :
    L (F * f) = G * L f := by
  rw [monomials f,mul_sum,map_sum,map_sum,mul_sum]
  exact sum_congr rfl fun x _ => by rw [mul_smul_comm,map_smul,map_smul,h,mul_smul_comm]

lemma expanded {t : ℕ} (h : Layer w d f) :
    Layer w (t*d) (expand t f) := by
  rw [monomials f,map_sum]
  apply sum_at
  intro x hx
  rw [map_smul,mon,expand_monomial]
  apply smul_at
  have he := basis w (t • x) (1:K)
  rw [map_nsmul,smul_eq_mul,h _ hx] at he
  exact he

end
end ExponentOperators
