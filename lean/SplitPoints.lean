import Mathlib

/- Chapter 7. One root of a monic integral equation near each multiple of four. The sign at the two endpoints is opposite, with magnitude at least one. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

def ctr (i : Fin (d+1)) : ℝ := 4 * (i.val : ℝ)

def testPoly (d : ℕ) (x : ℝ) := ∏ j : Fin (d+1), (x - ctr j)

lemma gap {i j : Fin (d+1)} (h : i ≠ j) : ctr i + 4 ≤ ctr j ∨ ctr j + 4 ≤ ctr i := by
  unfold ctr
  rcases lt_or_gt_of_ne h with hi|hi
  · have l : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hi)
    left; linarith
  have l : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from hi)
  right; linarith

lemma sides (i : Fin (d+1)) :
    testPoly d (ctr i+1) * testPoly d (ctr i-1) ≤ -1 := by
  rw [testPoly,testPoly,← Finset.prod_mul_distrib,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [add_sub_cancel_left,sub_right_comm (ctr i) (1:ℝ) (ctr i),sub_self,zero_sub,one_mul,neg_mul]
  apply neg_le_neg
  apply Finset.one_le_prod₀
  intro j hj
  have h : j ≠ i := (Finset.mem_erase.mp hj).1
  rcases gap h with g|g
  · nlinarith [sq_nonneg (ctr i-ctr j-4)]
  nlinarith [sq_nonneg (ctr j-ctr i-4)]

end Ledger.Lift

end

