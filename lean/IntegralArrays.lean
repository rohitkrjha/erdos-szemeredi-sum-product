import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int

/- A dyadic row bound on integral matrices. It is preserved by
copying a block and adds on composition. -/
set_option autoImplicit false
set_option maxHeartbeats 570000
namespace IntegralArrays
noncomputable section
open Classical Finset

variable {I J U : Type} [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [DecidableEq U]
  {a b : ℕ} {A C : Matrix I I ℤ}

def Height (a : ℕ) (A : Matrix I I ℤ) :=
  ∀ i, ∑ j, (A i j).natAbs ≤ 2^a

structure Good (a : ℕ) (A : Matrix I I ℤ) : Prop where
  height : Height a A
  det : A.det ≠ 0

lemma entry_bound (h : Good a A) (i j : I) : (A i j).natAbs ≤ 2^a :=
  (single_le_sum (f:=fun k => (A i k).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (h.height i)

lemma up (h : Good a A) (h' : a ≤ b) : Good b A :=
  ⟨fun i => (h.height i).trans (Nat.pow_le_pow_right (by decide) h'),h.det⟩

lemma join (ha : Good a A) (hc : Good b C) : Good (a+b) (A*C) := by
  refine ⟨?_,by rw [Matrix.det_mul]; exact mul_ne_zero ha.det hc.det⟩
  intro i
  calc
    _ ≤ ∑ j, ∑ k, (A i k).natAbs * (C k j).natAbs := by
      apply sum_le_sum
      intro j _
      rw [Matrix.mul_apply]
      refine (Int.natAbs_sum_le _ _).trans_eq ?_
      simp only [Int.natAbs_mul]
    _ ≤ (∑ k, (A i k).natAbs) * 2^b := by
      rw [sum_comm,sum_mul]
      exact sum_le_sum fun k _ => by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (hc.height k)
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ (ha.height i)

lemma labels (ha : Good a A) (e : J ≃ I) :
    Good a (A.submatrix e e) := by
  refine ⟨?_,by rw [Matrix.det_submatrix_equiv_self]; exact ha.det⟩
  intro i
  exact (e.sum_comp (fun j => (A (e i) j).natAbs)).le.trans (ha.height _)

lemma blocks (M : J → Matrix I I ℤ) (h : ∀ j, Good a (M j)) :
    Good a (Matrix.blockDiagonal M) := by
  constructor
  · rintro ⟨i,j⟩
    rw [Fintype.sum_prod_type]
    simpa [Matrix.blockDiagonal_apply,apply_ite Int.natAbs] using (h j).height i
  rw [Matrix.det_blockDiagonal]
  exact prod_ne_zero_iff.mpr fun j _ => (h j).det

def perm (σ : Equiv.Perm I) : Matrix I I ℤ := (1 : Matrix I I ℤ).submatrix σ id

omit [Fintype I] in
lemma perm_apply (σ : Equiv.Perm I) (i j : I) :
    perm σ i j = if σ i = j then 1 else 0 := Matrix.one_apply

lemma reorder (σ : Equiv.Perm I) : Good 0 (perm σ) := by
  constructor
  · intro i
    simp [perm_apply,apply_ite Int.natAbs]
  rw [perm,Matrix.det_permute,Matrix.det_one,mul_one]
  simp

end
end IntegralArrays
