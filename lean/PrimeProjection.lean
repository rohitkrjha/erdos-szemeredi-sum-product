import ProbeSamples

/- Descent of the polynomial matrix certificates to the prime subfield.
A coefficientwise additive retraction commutes with integral translations. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
namespace PrimeProjection
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittTools WittGrading PivotEnergy
open WittEvaluation JetBounds IntegralExpressions TaylorProbes LabelSelection
open SlotCounts (Slot Expn)

variable {α β γ I L K k : Type} [Field K] [Field k] {p s J D : ℕ} [Fact p.Prime]

variable [Algebra k K] (u : K →ₗ[k] k)

def pull : MvPolynomial α K →+ MvPolynomial α k :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv k :
    MvPolynomial α K ≃ₗ[k] (α →₀ ℕ) →₀ K)
  let e' := (AddMonoidAlgebra.coeffLinearEquiv k :
    MvPolynomial α k ≃ₗ[k] (α →₀ ℕ) →₀ k)
  e'.symm.toLinearMap.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom u.toAddMonoidHom).comp e.toLinearMap.toAddMonoidHom)

lemma pull_coeff (f : MvPolynomial α K) (a : α →₀ ℕ) : (pull u f).coeff a = u (f.coeff a) :=
  rfl

lemma weight {w : α → ℤ} {d : ℤ} {f : MvPolynomial α K} (hf : Bound w d f) :
    Bound w d (pull u f) := by
  intro i hi
  apply hf
  rw [mem_support_iff] at hi ⊢
  exact fun he => hi (by rw [pull_coeff,he,map_zero])

lemma pull_C (c : K) : pull u (C c : MvPolynomial α K) = C (u c) := by
  ext i
  rw [pull_coeff,coeff_C,coeff_C]
  split <;> simp

lemma pull_mul (f : MvPolynomial α K) (g : MvPolynomial α k) :
    pull u (f * MvPolynomial.map (algebraMap k K) g) = pull u f * g := by
  ext i
  rw [pull_coeff,coeff_mul,map_sum,coeff_mul]
  apply sum_congr rfl
  intro a _
  rw [coeff_map,pull_coeff,mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

lemma pull_X (f : MvPolynomial α K) (i : α) : pull u (f * X i) = pull u f * X i := by
  simpa only [map_X] using pull_mul u f (X i)

lemma shift_X (k : Type) [Field k] (p s : ℕ) [Fact p.Prime] (x : α → ℤ) (i : α)
    (j : Fin (s+1)) : shift (pointZ p s k x) (X (i,j)) =
      (vars p (s+1) k i + (x i:W p (s+1) (Scalar α s k))).coeff j := by
  rw [shift,run_X,pointZ,map_intCast]

lemma shift_base (p s : ℕ) [Fact p.Prime] (x : α → ℤ) (i : Slot α s) :
    MvPolynomial.map (algebraMap k K) (shift (pointZ p s k x) (X i)) =
      shift (pointZ p s K x) (X i) := by
  obtain ⟨i,j⟩ := i
  rw [shift_X,shift_X]
  let φ := MvPolynomial.map (σ := Slot α s) (algebraMap k K)
  have he : change p (s+1) φ (vars p (s+1) k i) = vars p (s+1) K i := by
    ext j : 1
    exact map_X (algebraMap k K) (i,j)
  change (change p (s+1) φ (vars p (s+1) k i + (x i:W p (s+1) (Scalar α s k)))).coeff j = _
  rw [map_add,he,map_intCast]

lemma pull_shift (p : ℕ) [Fact p.Prime] (x : α → ℤ) (f : Scalar α s K) :
    pull u (shift (pointZ p s K x) f) = shift (pointZ p s k x) (pull u f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [shift_C,pull_C,shift_C]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,← shift_base (k := k),pull_mul,hf,pull_X,map_mul]

lemma pull_high {x : α → ℤ} {d : ℤ} {f : Scalar α s K} (h : High (pointZ p s K x) d f) :
    High (pointZ p s k x) d (pull u f) := by
  rw [High,← pull_shift]
  exact weight u h

lemma pull_response [Fintype β] (w : β → MvPolynomial α K) (M : Matrix β γ ℤ) (q : γ) :
    pull u (response w M q) = response (fun i => pull u (w i)) M q := by
  rw [response,response,map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,mul_comm]

lemma descend [Fintype β] {x : I → α → ℤ} {M : I → L → Matrix β γ ℤ}
    (h : Certified x M s J D p K) (k : Type) [Field k] [Algebra k K] :
    Certified x M s J D p k := by
  have hi : Function.Injective (Algebra.linearMap k K) := (algebraMap k K).injective
  obtain ⟨u,hu⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  have ho : u 1 = 1 := by simpa using LinearMap.congr_fun hu 1
  have hone : pull u (1 : Scalar α s K) = 1 := by
    simpa only [map_one,ho] using pull_C (α := Slot α s) u 1
  intro t r
  obtain ⟨w,hw,hg,he⟩ := h t r
  refine ⟨fun i => pull u (w i),fun i => weight u (hw i),?_,?_⟩
  · intro i l a q
    simpa only [map_sub,pull_response] using pull_high u (hg i l a q)
  intro l q
  simpa only [map_sub,pull_response,apply_ite (pull u),hone,map_zero] using pull_high u (he l q)

theorem prime [Fintype β] [CharP K p] {x : I → α → ℤ} {M : I → L → Matrix β γ ℤ}
    (h : Certified x M s J D p K) : Certified x M s J D p (ZMod p) := by
  let := ZMod.algebra K p
  exact descend h _

end
end PrimeProjection
