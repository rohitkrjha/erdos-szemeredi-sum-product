import BlockPolynomials

/- Substitution on the separate blocks commutes with products.
This identifies the tensor of coefficient matrices with the
operation on all the variables. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
namespace BlockMaps
noncomputable section
open Classical Finset MvPolynomial SignedWeights BlockPolynomials
open Finsupp (weight)

variable {J α β γ K : Type} [Fintype J] [Fintype α] [Fintype β] [Fintype γ] [Field K]
  {V : Finset (α →₀ ℕ)}

abbrev Hom (α β K : Type) [Field K] := MvPolynomial α K →ₐ[K] MvPolynomial β K

def change (u : J → Hom α β K) :=
  aeval (R:=K) (fun i : J × α => place K i.1 (u i.1 (X i.2)))

omit [Fintype J] [Fintype α] [Fintype β] in
lemma single (u : J → Hom α β K) (j : J) (f : MvPolynomial α K) :
    change u (place K j f) = place K j (u j f) := by
  have he : (change u).comp (place K j) = (place K j).comp (u j) := by
    ext i
    simp [change,place]
  exact DFunLike.congr_fun he f

omit [Fintype J] [Fintype α] [Fintype β] [Fintype γ] in
lemma composite (u : J → Hom β γ K) (v : J → Hom α β K) :
    (change u).comp (change v) = change (fun j => (u j).comp (v j)) := by
  ext ⟨i,a⟩
  simp only [AlgHom.comp_apply]
  have hx {X₁ X₂ : Type} (w : J → Hom X₁ X₂ K) (a : X₁) :
      change w (X (i,a)) = place K i (w i (X a)) := aeval_X _ _
  rw [hx,hx,single,AlgHom.comp_apply]

omit [Fintype α] [Fintype β] in
lemma block (u : J → Hom α β K) (f : J → MvPolynomial α K) :
    change u (combine f) = combine fun j => u j (f j) := by
  simp only [combine,map_prod,single]

omit [Fintype β] in
lemma image (u : J → Hom α β K) (x : J → α →₀ ℕ) (c : K) :
    change u (monomial (merge x) c) =
      C c * combine (fun j => u j (monomial (x j) 1)) := by
  have he : combine (fun j => monomial (x j) (1:K)) = monomial (merge x) 1 := by
    rw [collected x (fun _ => (1:K)),prod_const_one]
  rw [← block,he,← show change u (C c) = C c from (change u).commutes c,← map_mul,C_mul_monomial,mul_one]

lemma coefficients (u : J → Hom α β K) {f : MvPolynomial (J × α) K} (h : Shaped V f)
    (y : J → β →₀ ℕ) :
    (change u f).coeff (merge y) =
      ∑ v : J → ↥V, f.coeff (index v) * ∏ j, (u j (monomial (v j).val 1)).coeff (y j) := by
  conv_lhs => rw [series h,map_sum,coeff_sum]
  apply sum_congr rfl
  intro v _
  rw [index,image,coeff_C_mul,combine_coeff]

omit [Fintype J] [Fintype α] in
lemma place_aeval (j : J) (f : MvPolynomial α K) :
    place K j f = aeval (fun i => X (j,i)) f := by
  congr 1
  ext i
  simp [place]

omit [Fintype J] [Fintype α] [Fintype β] in
lemma transfer (u : J → Hom α β K) {w : J × α → ℤ} {v : J × β → ℤ} {d : ℤ}
    {f : MvPolynomial (J × α) K} (h : Bound w d f)
    (hu : ∀ j i, Bound (fun a => v (j,a)) (w (j,i)) (u j (X i))) :
    Bound v d (change u f) := by
  apply h.substitute
  rintro ⟨j,i⟩
  rw [place_aeval]
  exact (hu j i).substitute (fun x => Bound.var v (j,x))

omit [Fintype J] [Fintype α] [Fintype β] in
lemma transfer_local (u : J → Hom α β K) (j : J) {w : α → ℤ} {v : β → ℤ} {d : ℤ}
    {f : MvPolynomial (J × α) K} (h : Bound (localWeight j w) d f)
    (hu : ∀ i, Bound v (w i) (u j (X i))) :
    Bound (localWeight j v) d (change u f) := by
  apply transfer u h
  intro k i
  by_cases e : k = j
  · subst k
    simpa only [localWeight,ite_true] using hu i
  simp only [localWeight,ite_eq_right e]
  exact Bound.by_var _ (fun _ => le_rfl)

lemma combined_bound (w : α → ℤ) {d : ℤ} (f : J → MvPolynomial α K)
    (h : ∀ j, Bound w d (f j)) (j : J) :
    Bound (localWeight j w) d (combine f) := by
  have hv (y : J → α →₀ ℕ) (hy : merge y ∈ (combine f).support) :
      weight (localWeight j w) (merge y) ≤ d := by
    rw [one_weight,part_merge]
    rw [mem_support_iff,combine_coeff] at hy
    exact h j _ (mem_support_iff.mpr (fun he => hy (prod_eq_zero (mem_univ j) he)))
  intro x hx
  simpa only [merge_part] using hv (part x) (by rw [merge_part]; exact hx)

end
end BlockMaps
