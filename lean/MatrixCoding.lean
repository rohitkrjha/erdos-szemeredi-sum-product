import ArrayActions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin

/- Encoding a tuple map in ordinary coordinates. In particular
we can bound the vertical concatenation of all first-stage errors
by the cost of the single map through which they factor. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
namespace MatrixCoding
noncomputable section
open Classical Finset ArrayActions Module

variable {I J B V W K : Type} [Field K] [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B]

def bundle (K I B : Type) [Field K] : (I × B → K) →ₗ[K] (I → B → K) where
  toFun x i b := x (i,b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flat (K I B : Type) [Field K] : (I → B → K) →ₗ[K] (I × B → K) where
  toFun x i := x i.1 i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def encode (f : (I → B → K) →ₗ[K] (I → V → K)) :=
  LinearMap.toMatrix' (((flat K I V).comp f).comp (bundle K I B))

lemma rank_le (f : (I → B → K) →ₗ[K] (I → V → K)) :
    (encode f).rank ≤ finrank K (LinearMap.range f) := by
  have he : (encode f).mulVecLin = ((flat K I V).comp f).comp (bundle K I B) := by
    apply LinearMap.ext
    intro x
    exact LinearMap.toMatrix'_mulVec _ _
  rw [Matrix.rank,he]
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans ?_
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

lemma product [Fintype V] [DecidableEq V] (f : (I → B → K) →ₗ[K] (I → V → K))
    (g : (I → V → K) →ₗ[K] (I → W → K)) :
    encode (g.comp f) = encode g * encode f := by
  unfold encode
  rw [← LinearMap.toMatrix'_comp]
  rfl

def stack (F : J → Matrix V B K) : Matrix (J × V) B K := Matrix.of fun p b => F p.1 p.2 b

omit [Fintype B] [DecidableEq B] in
lemma stack_product [Fintype V] (F : J → Matrix W V K) (G : Matrix V B K) :
    stack (fun j => F j * G) = stack F * G := rfl

lemma stack_bound [Fintype V] [DecidableEq V]
    (f : (I → B → K) →ₗ[K] (I → V → K))
    (g : J → (I → V → K) →ₗ[K] (I → W → K)) :
    (stack (fun j => encode ((g j).comp f))).rank ≤ finrank K (LinearMap.range f) := by
  simp_rw [product]
  rw [stack_product]
  exact (Matrix.rank_mul_le_right _ _).trans (rank_le f)

omit [Fintype I] [Fintype B] in
lemma basis (j : I) (b : B) (i : I) :
    bundle K I B (Pi.single (j,b) 1) i = if i = j then Pi.single b 1 else 0 := by
  funext a
  simp only [bundle,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,Prod.mk.injEq]
  by_cases h : i = j <;> simp [h,Pi.single_apply]

lemma entries (A : Matrix I I ℤ) (s t : I → (B → K) →ₗ[K] (V → K))
    (i j : I) (v : V) (b : B) :
    encode (error A s t) (i,v) (j,b) =
      (A i j:K) * (LinearMap.toMatrix' (s j) v b - LinearMap.toMatrix' (t i) v b) := by
  change error A s t (bundle K I B (Pi.single (j,b) 1)) i v = _
  simp only [error,LinearMap.sub_apply,LinearMap.comp_apply,Pi.sub_apply,lift_eval,diag_eval,basis,
    LinearMap.toMatrix'_apply]
  simp [apply_ite,ite_apply,Finset.sum_apply,mul_sub]

lemma encoded_projection [Fintype V] [DecidableEq V]
    (p : (V → K) →ₗ[K] (B → K)) (s : (B → K) →ₗ[K] (V → K)) (h : Function.LeftInverse p s) :
    LinearMap.toMatrix' p * LinearMap.toMatrix' s = 1 := by
  rw [← LinearMap.toMatrix'_comp,show p.comp s = LinearMap.id from LinearMap.ext h,
    LinearMap.toMatrix'_id]

def delta (A : Matrix I I ℤ) (s t : I → Matrix V B K) : Matrix (I × V) (I × B) K :=
  Matrix.of fun i j => (A i.1 j.1:K) * (s j.1 i.2 j.2 - t i.1 i.2 j.2)

lemma split [Fintype V] [DecidableEq V] (A : Matrix I I ℤ) (D : J → Matrix I I ℤ)
    (s t : I → (B → K) →ₗ[K] (V → K)) (u : J → I → (B → K) →ₗ[K] (V → K)) :
    ∃ W W' : J → Matrix (I × V) (I × B) K,
      (∀ j, delta (D j*A) (fun i => LinearMap.toMatrix' (s i))
        (fun i => LinearMap.toMatrix' (u j i)) = W j + W' j) ∧
      (stack W).rank ≤ cost A s t ∧ ∀ j, (W' j).rank ≤ cost (D j) t (u j) := by
  refine ⟨fun j => encode ((lift K (V → K) (D j)).comp (error A s t)),
    fun j => encode ((error (D j) t (u j)).comp (lift K (B → K) A)),?_,
    stack_bound (error A s t) (fun j => lift K (V → K) (D j)),?_⟩
  · intro j
    have he : delta (D j*A) (fun i => LinearMap.toMatrix' (s i))
        (fun i => LinearMap.toMatrix' (u j i)) = encode (error (D j*A) s (u j)) := by
      ext ⟨i,v⟩ ⟨k,b⟩
      exact (entries _ s (u j) i k v b).symm
    rw [he,split_error (D j) A s t (u j)]
    unfold encode
    rw [LinearMap.comp_add,LinearMap.add_comp,map_add]
  intro j
  exact (rank_le _).trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

end
end MatrixCoding
