import BoxTranslation

/- Bounds for the active lattice region. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}

lemma size_add (u v : Grid) : size (u+v) ≤ size u + size v := by
  simp only [size,Prod.fst_add,Prod.snd_add,Int.cast_add]
  linarith only [abs_add_le (u.1:ℝ) v.1,abs_add_le (u.2:ℝ) v.2]

lemma size_smul (n : ℕ) (v : Grid) : size (n • v) = n * size v := by
  simp [size,abs_mul,mul_add]

lemma size_index (i : Box n) : size (atGrid i) ≤ 2 * n := by
  simp only [size,atGrid,Int.cast_natCast,Nat.abs_cast]
  have a : (i.1.val : ℝ) < n := by exact_mod_cast i.1.isLt
  have b : (i.2.val : ℝ) < n := by exact_mod_cast i.2.isLt
  linarith

lemma size_noise (i : Toss m r) : size (noise i) ≤ 4 * r := by
  apply (size_add _ _).trans
  linarith only [size_index i.2.1,size_index i.2.2]

lemma covers (C : ℝ) : ∃ K : Finset Grid, ∀ x, x ∈ K ↔ size x ≤ C := by
  obtain ⟨a,ha⟩ := exists_int_gt C
  let D := Finset.Icc (-a) a
  refine ⟨(D ×ˢ D).filter fun t => size t ≤ C,fun x => Finset.mem_filter.trans ?_⟩
  refine and_iff_right_of_imp ?_
  intro h
  apply Finset.mem_product.mpr
  have b (z : ℤ) (e : |(z:ℝ)| ≤ C) : z ∈ D := by
    apply Finset.mem_Icc.mpr
    exact_mod_cast abs_le.mp (e.trans ha.le)
  unfold size at h
  exact ⟨b _ (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h),
    b _ (le_trans (le_add_of_nonneg_left (abs_nonneg _)) h)⟩


end
end Ledger.Smooth
