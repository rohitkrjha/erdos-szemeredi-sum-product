import RootEquation
import TraceRing

/- Chapter 7. Realize multiplication by the roots as an integer linear operator. Integer combinations of shifted powers then belong to the trace ring. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

open Matrix

lemma column (j : Fin (d+1)) :
    ∃ c : Fin (d+1) → ℤ, ∀ i, pt d i * pt d i ^ j.val = ∑ k, pt d i ^ k.val * (c k:ℝ) := by
  by_cases h : j.val + 1 < d + 1
  · let l : Fin (d+1) := ⟨j.val+1,h⟩
    exact ⟨fun k => if k = l then 1 else 0,fun i => by simp [l,pow_succ',mul_ite]⟩
  obtain ⟨a,ha⟩ := highest d
  refine ⟨a, fun i => ?_⟩
  rw [← pow_succ',show j.val+1 = d+1 by omega,ha]

lemma pt_mem (d : ℕ) : pt d ∈ alg d := by
  choose c hc using fun j : Fin (d+1) => column j
  refine ⟨Matrix.of fun i j => c j i,?_⟩
  ext i j
  rw [Matrix.diagonal_mul,Matrix.mul_apply]
  exact hc j i

def basis (m : ℕ) (j : Fin (d+1)) (i : Fin (d+1)) : ℝ := pt d i ^ m * pt d i ^ j.val

lemma basis_mem (m : ℕ) (j : Fin (d+1)) : basis m j ∈ alg d :=
  (alg d).mul_mem ((alg d).pow_mem (pt_mem d) m) ((alg d).pow_mem (pt_mem d) j.val)

def evalZ (m : ℕ) (c : Fin (d+1) → ℤ) (i : Fin (d+1)) := ∑ j, basis m j i * (c j:ℝ)

lemma evalZ_mem (m : ℕ) (c : Fin (d+1) → ℤ) : evalZ m c ∈ alg d := by
  have h (j : Fin (d+1)) : basis m j * (c j:Row d) ∈ alg d :=
    (alg d).mul_mem (basis_mem m j) (by simp)
  have e : evalZ m c = ∑ j, basis m j * (c j:Row d) := by
    ext
    simp [evalZ,Finset.sum_apply]
  rw [e]
  exact (alg d).sum_mem fun i _ => h i

end Ledger.Lift

end

