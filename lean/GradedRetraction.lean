import EncodedTests

/- The algebraic requirement for polarization. In degrees
through D, the compressed module maps powers of the linear
system to ordinary variables. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace GradedRetraction
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
open Finsupp (weight)

variable {α β γ K : Type} [Field K] {w : α → ℕ} {v : β → ℕ} {d e : ℕ}
  {f g : MvPolynomial α K}

def signed (a : ℤ) (w : α → ℕ) := fun i => a * (w i:ℤ)

lemma stat (a : ℤ) (w : α → ℕ) (x : α →₀ ℕ) :
    weight (signed a w) x = a * weight w x := by
  unfold signed
  rw [stat_mul,stat_nat]

lemma estimate (h : Layer w d f) (a : ℤ) :
    Bound (signed a w) (a*d) f := by
  intro x hx
  rw [stat,h _ hx]

lemma certify (h : ∀ a : ℤ, Bound (signed a w) (a*d) f) :
    Layer w d f := by
  intro x hx
  have h₁ := h 1 x hx
  have h₂ := h (-1) x hx
  rw [stat] at h₁ h₂
  omega

lemma basis (w : α → ℕ) (x : α →₀ ℕ) (c : K) :
    Layer w (weight w x) (monomial x c) := by
  intro y hy
  rw [mem_support_iff,coeff_monomial] at hy
  have h : x = y := Classical.byContradiction fun hn => hy (ite_eq_right hn)
  rw [h]

lemma basis_one (K : Type) [Field K] (w : α → ℕ) (x : α →₀ ℕ) :
    Layer w (weight w x) (mon K x) := basis _ _ _

lemma variable_at (K : Type) [Field K] (w : α → ℕ) (x : α) :
    Layer w (w x) (X x : MvPolynomial α K) :=
  certify fun _ => Bound.var _ _

lemma scalars (w : α → ℕ) (c : K) : Layer w 0 (C c) :=
  certify fun a => by simpa using Bound.const (signed a w) c

lemma empty (K : Type) [Field K] (w : α → ℕ) (d : ℕ) :
    Layer w d (0 : MvPolynomial α K) := certify fun _ => Bound.zero _ _

lemma add_at (hf : Layer w d f) (hg : Layer w d g) :
    Layer w d (f+g) := certify fun a => (estimate hf a).add (estimate hg a)

lemma sub_at (hf : Layer w d f) (hg : Layer w d g) :
    Layer w d (f-g) := certify fun a => (estimate hf a).sub (estimate hg a)

lemma sum_at {s : Finset β} {F : β → MvPolynomial α K}
    (h : ∀ i ∈ s, Layer w d (F i)) : Layer w d (∑ i ∈ s, F i) :=
  certify fun a => Bound.sum fun i hi => estimate (h i hi) a

lemma mul_at (hf : Layer w d f) (hg : Layer w e g) :
    Layer w (d+e) (f*g) := by
  apply certify
  intro a
  rw [Nat.cast_add,mul_add]
  exact (estimate hf a).mul (estimate hg a)

lemma pow_at (hf : Layer w d f) (m : ℕ) : Layer w (m*d) (f^m) := by
  apply certify
  intro a
  rw [Nat.cast_mul,mul_left_comm]
  exact (estimate hf a).pow _

lemma smul_at (hf : Layer w d f) (c : K) : Layer w d (c • f) := by
  rw [smul_eq_C_mul]
  simpa only [zero_add] using mul_at (scalars w c) hf

lemma subst_at {y : α → MvPolynomial β K} (hf : Layer w d f)
    (hy : ∀ i, Layer v (w i) (y i)) : Layer v d (aeval y f) :=
  certify fun a => (estimate hf a).substitute (fun i => estimate (hy i) a)

structure Retract (w : α → ℕ) (v : β → ℕ) (E : β → MvPolynomial α K)
    (D : ℕ) (limit : α → ℕ) where
  L : MvPolynomial α K →ₗ[K] MvPolynomial β K
  unit : L 1 = 1
  grade : ∀ {d f}, Layer w d f → Layer v d (L f)
  act : ∀ i {d f}, Layer w d f → v i + d ≤ D → L (E i * f) = X i * L f
  delete : ∀ i f, L (X i ^ limit i * f) = 0

variable {E : β → MvPolynomial α K} {D : ℕ} {limit : α → ℕ}

lemma lost (R : Retract w v E D limit) {x : α →₀ ℕ}
    (hx : R.L (mon K x) ≠ 0) (i : α) : x i < limit i := by
  by_contra! h
  apply hx
  have he : x - Finsupp.single i (limit i) + Finsupp.single i (limit i) = x :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)
  rw [mon,← he,monomial_add_single,mul_comm,R.delete]

end
end GradedRetraction
