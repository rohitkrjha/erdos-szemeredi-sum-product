import SplitPoints

/- Chapter 7. Control the size of all roots and obtain a much smaller bound at the distinguished root. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}

lemma others (i : Fin (d+1)) (x : ℝ) (e : |x - ctr i| ≤ 1) :
    |x - ctr i| * 2^d ≤ |testPoly d x| := by
  rw [testPoly,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),abs_mul,Finset.abs_prod]
  have k : (Finset.univ.erase i).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  conv_lhs => rw [← k,← Finset.prod_const]
  apply Finset.prod_le_prod₀ (fun _ _ => by norm_num)
  intro j hj
  rw [abs_le] at e
  rcases gap (Finset.mem_erase.mp hj).1 with h|h
  · exact le_trans (by linarith : 2 ≤ x - ctr j) (le_abs_self _)
  exact le_trans (by linarith : 2 ≤ -(x - ctr j)) (neg_le_abs _)

lemma end_large (i : Fin (d+1)) (x : ℝ) (e : |x - ctr i| = 1)
    (h : 0 ≤ testPoly d x) : 1 ≤ testPoly d x := by
  have t := others i x e.le
  rw [e,one_mul,abs_of_nonneg h] at t
  exact (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans t

lemma root_exists (i : Fin (d+1)) : ∃ x, testPoly d x = 1 ∧ |x - ctr i| ≤ 1 := by
  have z : testPoly d (ctr i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have c : Continuous (testPoly d) := by unfold testPoly; fun_prop
  by_cases h : 0 ≤ testPoly d (ctr i+1)
  · have h' := end_large i (ctr i+1) (by simp) h
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc (show ctr i ≤ ctr i+1 by linarith)
      c.continuousOn (show (1:ℝ) ∈ Set.Icc (testPoly d (ctr i)) (testPoly d (ctr i+1)) from ⟨by rw [z];norm_num,h'⟩)
    exact ⟨x,e,abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩
  have a : 0 ≤ testPoly d (ctr i-1) := by
    by_contra! hu
    linarith [sides i,mul_pos_of_neg_of_neg (lt_of_not_ge h) hu]
  have a' := end_large i (ctr i-1) (by rw [sub_right_comm,sub_self];norm_num) a
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc' (show ctr i-1 ≤ ctr i by linarith)
    c.continuousOn (show (1:ℝ) ∈ Set.Icc (testPoly d (ctr i)) (testPoly d (ctr i-1)) from ⟨by rw [z]; norm_num,a'⟩)
  exact ⟨x,e,abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩

end Ledger.Lift

end

