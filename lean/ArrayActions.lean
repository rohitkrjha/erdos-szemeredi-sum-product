import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Block

/- Integer matrices acting on tuples in an arbitrary vector space.
The common projection lets us measure leakage by one linear map. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace ArrayActions
noncomputable section
open Classical Finset Module
variable {I J U V B K : Type} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup B] [Module K B]
  [Fintype I] [Fintype J] [Fintype U]

def lift (K V : Type) [Field K] [AddCommGroup V] [Module K V] (A : Matrix I J ℤ) :
    (J → V) →ₗ[K] (I → V) where
  toFun x i := ∑ j, (A i j:K) • x j
  map_add' x y := by ext i; simp [smul_add,sum_add_distrib]
  map_smul' c x := by ext i; simp [Finset.smul_sum,smul_comm c]

def diag (s : I → B →ₗ[K] V) : (I → B) →ₗ[K] (I → V) where
  toFun x i := s i (x i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp

def error (A : Matrix I J ℤ) (s : J → B →ₗ[K] V) (t : I → B →ₗ[K] V) :=
  (lift K V A).comp (diag s) - (diag t).comp (lift K B A)

omit [Fintype I] in
lemma lift_eval (A : Matrix I J ℤ) (x : J → V) (i : I) :
    lift K V A x i = ∑ j, (A i j:K) • x j := rfl

omit [Fintype I] in
lemma diag_eval (s : I → B →ₗ[K] V) (x : I → B) (i : I) :
    diag s x i = s i (x i) := rfl

omit [Fintype I] in
lemma lift_mul (A : Matrix I J ℤ) (C : Matrix J U ℤ) :
    lift K V (A*C) = (lift K V A).comp (lift K V C) := by
  ext x i
  simp only [lift_eval,LinearMap.comp_apply,Matrix.mul_apply,Int.cast_sum,
    Int.cast_mul,sum_smul,Finset.smul_sum,smul_smul]
  rw [sum_comm]

omit [Fintype I] in
lemma split_error (A : Matrix I J ℤ) (C : Matrix J U ℤ)
    (s : U → B →ₗ[K] V) (t : J → B →ₗ[K] V) (u : I → B →ₗ[K] V) :
    error (A*C) s u =
      (lift K V A).comp (error C s t) + (error A t u).comp (lift K B C) := by
  ext x i
  simp only [error,lift_mul,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    map_sub,Pi.add_apply,Pi.sub_apply]
  abel

def cost (A : Matrix I J ℤ) (s : J → B →ₗ[K] V) (t : I → B →ₗ[K] V) :=
  finrank K (LinearMap.range (error A s t))

variable [FiniteDimensional K B]

omit [Fintype I] in
lemma total_rank (A : Matrix I J ℤ) (s : J → B →ₗ[K] V) (t : I → B →ₗ[K] V) :
    cost A s t + finrank K (LinearMap.ker (error A s t)) = Fintype.card J * finrank K B := by
  rw [cost,LinearMap.finrank_range_add_finrank_ker,finrank_pi_fintype]
  simp

omit [Fintype I] in
lemma chain (A : Matrix I J ℤ) (C : Matrix J U ℤ)
    (s : U → B →ₗ[K] V) (t : J → B →ₗ[K] V) (u : I → B →ₗ[K] V) :
    cost (A*C) s u ≤ cost C s t + cost A t u := by
  unfold cost
  rw [split_error A C s t u]
  let L := (lift K V A).comp (error C s t)
  let R := (error A t u).comp (lift K B C)
  have ha : finrank K (LinearMap.range L) ≤ finrank K (LinearMap.range (error C s t)) := by
    unfold L
    rw [LinearMap.range_comp]
    exact Submodule.finrank_map_le _ _
  have hb := Submodule.finrank_mono (LinearMap.range_comp_le_range (lift K B C) (error A t u))
  have hc := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L) (LinearMap.range R)
  refine (Submodule.finrank_mono (LinearMap.range_add_le L R)).trans ?_
  exact (Nat.le_add_right _ _).trans (hc.le.trans (Nat.add_le_add ha hb))

omit [Fintype I] in
lemma independent_bound {A : Matrix I J ℤ} {s : J → B →ₗ[K] V} {t : I → B →ₗ[K] V}
    {x : U → (J → B)} (hi : LinearIndependent K x)
    (he : ∀ u, error A s t (x u) = 0) :
    cost A s t + Fintype.card U ≤ Fintype.card J * finrank K B := by
  let z : U → LinearMap.ker (error A s t) := fun i => ⟨x i,LinearMap.mem_ker.mpr (he i)⟩
  have hz : LinearIndependent K z :=
    LinearIndependent.of_comp (LinearMap.ker (error A s t)).subtype hi
  exact (Nat.add_le_add_left hz.fintype_card_le_finrank _).trans_eq (total_rank A s t)

omit [Fintype I] [FiniteDimensional K B] in
lemma projection (p : V →ₗ[K] B) (A : Matrix I J ℤ) (x : J → V) :
    lift K B A (fun j => p (x j)) = fun i => p (lift K V A x i) := by
  funext i
  simp only [lift_eval,map_sum,map_smul]

omit [FiniteDimensional K B] [Fintype I] in
lemma in_image {p : V →ₗ[K] B} {s : I → B →ₗ[K] V} (hs : ∀ i, Function.LeftInverse p (s i))
    {x : I → V} (hx : ∀ i, x i ∈ LinearMap.range (s i)) :
    diag s (fun i => p (x i)) = x := by
  funext i
  rw [diag_eval]
  obtain ⟨b,hb⟩ := hx i
  rw [← hb,hs i b]

omit [Fintype I] in
theorem image_bound {A : Matrix I J ℤ} {s : J → B →ₗ[K] V} {t : I → B →ₗ[K] V}
    (p : V →ₗ[K] B) (hs : ∀ j, Function.LeftInverse p (s j))
    (ht : ∀ i, Function.LeftInverse p (t i))
    {x : U → (J → V)} (hi : LinearIndependent K x)
    (hx : ∀ u j, x u j ∈ LinearMap.range (s j))
    (hy : ∀ u i, lift K V A (x u) i ∈ LinearMap.range (t i)) :
    cost A s t + Fintype.card U ≤ Fintype.card J * finrank K B := by
  let w : U → (J → B) := fun u j => p (x u j)
  have hw : (diag s) ∘ w = x := funext (fun u => in_image hs (hx u))
  have hh : LinearIndependent K w := LinearIndependent.of_comp (diag s) (by rw [hw]; exact hi)
  apply independent_bound hh
  intro u
  rw [error,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    show diag s (w u) = x u from congrFun hw u]
  dsimp only [w]
  rw [projection,in_image ht (hy u),sub_self]

end
end ArrayActions
