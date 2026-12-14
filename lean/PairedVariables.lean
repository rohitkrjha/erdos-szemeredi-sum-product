import SignedWeights

/- Keeping separate track of two sets of indeterminates. -/
set_option autoImplicit false
set_option maxHeartbeats 670000
namespace PairedVariables
noncomputable section
open Classical Finset MvPolynomial SignedWeights
open Finsupp (weight)

variable {α β γ K A R : Type} [CommRing K] [CommRing A] [CommRing R]
variable {w : α → ℤ} {v : β → ℤ} {f : MvPolynomial α K} {d : ℤ}

lemma pair_C (a : K) : sumAlgEquiv K α β (C a) = C (C a) :=
  (sumAlgEquiv K α β).commutes a

lemma pair_coeff (P : MvPolynomial (α ⊕ β) K) (x : α →₀ ℕ) (y : β →₀ ℕ) :
    ((sumAlgEquiv K α β P).coeff x).coeff y = P.coeff (x.sumElim y) := by
  induction P using MvPolynomial.induction_on generalizing x y with
  | C a =>
    have he : 0 = x.sumElim y ↔ 0 = x ∧ 0 = y := by
      constructor
      · intro h
        exact ⟨Finsupp.ext fun i => by simpa using DFunLike.congr_fun h (.inl i),
          Finsupp.ext fun i => by simpa using DFunLike.congr_fun h (.inr i)⟩
      rintro ⟨rfl,rfl⟩
      exact Finsupp.sumElim_zero_zero.symm
    by_cases h : 0 = x <;> simp [coeff_C,he,h]
  | add P Q hp hq => simp only [map_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq]
  | mul_X P i ih =>
    cases i with
    | inl i =>
      have he : x.sumElim y - Finsupp.single (.inl i) 1 =
          (x - Finsupp.single i 1).sumElim y := by
        ext j
        cases j <;> simp [Finsupp.single_apply]
      simp only [map_mul,sumAlgEquiv_X_inl,coeff_mul_X',he,Finsupp.mem_support_iff,
        Finsupp.sumElim_inl]
      split <;> simp [ih]
    | inr i =>
      have he : x.sumElim y - Finsupp.single (.inr i) 1 =
          x.sumElim (y - Finsupp.single i 1) := by
        ext j
        cases j <;> simp [Finsupp.single_apply]
      rw [map_mul,sumAlgEquiv_X_inr,mul_comm,coeff_C_mul]
      rw [mul_comm,coeff_mul_X',coeff_mul_X',he,ih]
      simp

lemma pair_bound {P : MvPolynomial (α ⊕ β) K}
    (hp : Bound (Sum.elim w v) d P) (x : α →₀ ℕ) :
    Bound v (d - weight w x) ((sumAlgEquiv K α β P).coeff x) := by
  intro y hy
  rw [mem_support_iff,pair_coeff] at hy
  have hz := hp _ (mem_support_iff.mpr hy)
  rw [Finsupp.weight_apply,Finsupp.sum_sumElim] at hz
  rw [le_sub_iff_add_le',Finsupp.weight_apply,Finsupp.weight_apply]
  exact hz

lemma linear_mul (P Q : MvPolynomial α K) (i : α) :
    (P*Q).coeff (Finsupp.single i 1) =
      P.coeff 0 * Q.coeff (Finsupp.single i 1) + P.coeff (Finsupp.single i 1) * Q.coeff 0 := by
  rw [coeff_mul,Finsupp.antidiagonal_single,Finset.sum_map]
  have h : HasAntidiagonal.antidiagonal (1:ℕ) = {(0,1),(1,0)} := by decide
  rw [h]
  simp

lemma pair_sym {P : MvPolynomial (α ⊕ α) K} (h : rename (Equiv.sumComm α α) P = P)
    (x y : α →₀ ℕ) : ((sumAlgEquiv K α α P).coeff x).coeff y =
      ((sumAlgEquiv K α α P).coeff y).coeff x := by
  have he : Finsupp.mapDomain (Equiv.sumComm α α) (x.sumElim y) = y.sumElim x := by
    ext i
    rw [Finsupp.mapDomain_equiv_apply]
    cases i <;> rfl
  rw [pair_coeff,pair_coeff,← he]
  have hh := coeff_rename_mapDomain (Equiv.sumComm α α) (Equiv.sumComm α α).injective P
    (x.sumElim y)
  rw [h] at hh
  exact hh.symm
end
end PairedVariables
