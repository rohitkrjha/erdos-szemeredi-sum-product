import SmallRoot

/- Chapter 7. Separate the roots and bound their growth under powering. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

def pt (d : ℕ) (i : Fin (d+1)) := (root_exists i).choose

lemma eq_one (i : Fin (d+1)) : testPoly d (pt d i) = 1 := (root_exists i).choose_spec.1
lemma near (i : Fin (d+1)) : |pt d i - ctr i| ≤ 1 := (root_exists i).choose_spec.2

lemma distinct (d : ℕ) : Function.Injective (pt d) := by
  intro i j e
  by_contra ht
  have a := abs_le.mp (near i)
  have b := abs_le.mp (near j)
  rcases gap ht with h|h <;> linarith

lemma nonzero (i : Fin (d+1)) : pt d i ≠ 0 := by
  intro h
  have z := eq_one i
  rw [h,testPoly,Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (d+1))) (by simp [ctr])] at z
  norm_num at z

lemma tiny (d : ℕ) : |pt d 0| ≤ ((2:ℝ)^d)⁻¹ := by
  have h := others _ _ (near (0 : Fin (d+1)))
  rw [eq_one,abs_one,show ctr (0 : Fin (d+1)) = 0 by simp [ctr],sub_zero] at h
  rwa [← one_div,le_div_iff₀ (by positivity)]

lemma size (i : Fin (d+1)) : |pt d i| ≤ 4*((d:ℝ)+1) := by
  have e := abs_le.mp (near i)
  unfold ctr at e
  have h : (i.val:ℝ) ≤ d := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i.val],by linarith⟩

end Ledger.Lift

end

