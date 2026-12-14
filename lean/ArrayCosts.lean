import ArrayActions
import IntegralArrays

/- Comparing the loss under permutations, simultaneous changes
of coordinates, and direct sums. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ArrayCosts
noncomputable section
open Classical Finset Module ArrayActions IntegralArrays

variable {I J U V W B K : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup B] [Module K B]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
lemma components [FiniteDimensional K B] (f : B →ₗ[K] V) (p : I → V →ₗ[K] W)
    (hp : ∀ x y, (∀ i, p i x = p i y) → x = y) :
    finrank K (LinearMap.range f) ≤
      ∑ i, finrank K (LinearMap.range ((p i).comp f)) := by
  let T : LinearMap.range f →ₗ[K] (∀ i, LinearMap.range ((p i).comp f)) :=
    LinearMap.pi fun i => ((p i).comp (LinearMap.range f).subtype).codRestrict _ (by
      rintro ⟨_,x,rfl⟩
      exact ⟨x,rfl⟩)
  have hi : Function.Injective T := by
    intro x y he
    apply Subtype.ext
    apply hp
    exact fun i => congrArg Subtype.val (congrFun he i)
  rw [← finrank_pi_fintype]
  exact LinearMap.finrank_le_finrank_of_injective hi

def column (j : J) : (I × J → V) →ₗ[K] (I → V) where
  toFun f i := f (i,j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] in
lemma lift_column (A : J → Matrix I I ℤ) (x : I × J → V) (j : J) :
    column (K:=K) j (lift K V (Matrix.blockDiagonal A) x) =
      lift K V (A j) (column (K:=K) j x) := by
  funext i
  change lift K V (Matrix.blockDiagonal A) x (i,j) = _
  rw [lift_eval,Fintype.sum_prod_type,lift_eval]
  simp [Matrix.blockDiagonal_apply,column,ite_smul]

omit [DecidableEq I] in
lemma block_sum [FiniteDimensional K B] (A : J → Matrix I I ℤ)
    (s t : I × J → B →ₗ[K] V) :
    cost (Matrix.blockDiagonal A) s t ≤
      ∑ j, cost (A j) (fun i => s (i,j)) (fun i => t (i,j)) := by
  refine (components (error (Matrix.blockDiagonal A) s t) (fun j : J => column (I:=I) (V:=V) (K:=K) j) ?_).trans ?_
  · intro x y h
    funext z
    exact congrFun (h z.2) z.1
  apply sum_le_sum
  intro j _
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  refine ⟨column (K:=K) j x,?_⟩
  rw [LinearMap.comp_apply,error,error,LinearMap.sub_apply,LinearMap.sub_apply,map_sub]
  simp only [LinearMap.comp_apply,lift_column]
  have hd : ∀ (y : I × J → B), column (K:=K) j (diag t y) =
      diag (fun i => t (i,j)) (column (K:=K) j y) := fun _ => rfl
  rw [hd,lift_column]
  rfl

lemma perm_action (σ : Equiv.Perm I) (x : I → V) (i : I) :
    lift K V (perm σ) x i = x (σ i) := by
  simp [lift_eval,perm_apply,ite_smul]

lemma perm_cost [FiniteDimensional K B] (σ : Equiv.Perm I) (s t : I → B →ₗ[K] V)
    (D : Finset I) (h : ∀ i, i ∉ D → s (σ i) = t i) :
    cost (perm σ) s t ≤ D.card * finrank K B := by
  refine (components (error (perm σ) s t)
    (fun i : I => LinearMap.proj i) (fun _ _ he => funext he)).trans ?_
  have hsum : (∑ i : I, if i ∈ D then finrank K B else 0) = D.card * finrank K B := by
    rw [← sum_filter]
    simp
  rw [← hsum]
  apply sum_le_sum
  intro i _
  have he : (LinearMap.proj i).comp (error (perm σ) s t) =
      (s (σ i)-t i).comp (LinearMap.proj (σ i)) := by
    ext x
    simp only [error,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.proj_apply,
      Pi.sub_apply,diag_eval,perm_action]
  rw [he]
  split
  · exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
      (LinearMap.finrank_range_le _)
  · rename_i hn
    simp [h i hn]

def changeIndex (K V : Type) [Field K] [AddCommGroup V] [Module K V] (e : J ≃ I) :
    (I → V) →ₗ[K] (J → V) where
  toFun f := f ∘ e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] [DecidableEq J] in
lemma lift_relabel (e : J ≃ I) (A : Matrix I I ℤ) (x : J → V) :
    lift K V (A.submatrix e e) x =
      changeIndex K V e (lift K V A (changeIndex K V e.symm x)) := by
  funext j
  simpa [lift_eval,changeIndex] using
    (e.sum_comp (fun i => (A (e j) i:K) • x (e.symm i)))

omit [DecidableEq I] [DecidableEq J] in
lemma relabel_cost [FiniteDimensional K B] (e : J ≃ I) (A : Matrix I I ℤ)
    (s t : I → B →ₗ[K] V) :
    cost (A.submatrix e e) (s ∘ e) (t ∘ e) ≤ cost A s t := by
  have he : error (A.submatrix e e) (s ∘ e) (t ∘ e) =
      ((changeIndex K V e).comp (error A s t)).comp (changeIndex K B e.symm) := by
    apply LinearMap.ext
    intro x
    simp only [error,LinearMap.comp_apply,LinearMap.sub_apply,lift_relabel,map_sub]
    have h : changeIndex K V e.symm (diag (s ∘ e) x) =
        diag s (changeIndex K B e.symm x) := by
      funext i
      simp [changeIndex,ArrayActions.diag]
    rw [h]
    rfl
  unfold cost
  rw [he]
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

end
end ArrayCosts
