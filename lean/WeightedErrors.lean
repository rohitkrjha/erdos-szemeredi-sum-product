import DyadicError

/- Error bounds for weighted sums of approximations. Precision is spent on the scalar height and the number of summands. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Dyad
noncomputable section
open Classical
open Real (log exp)


variable {m n k : ℕ} {x y a b : ℝ}

lemma Close.scale (h : Close (n+m) x y) (q : Short m a) :
    Close n (a*x) (a*y) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := q.2
  refine ⟨w*z,?_⟩
  rw [Int.cast_mul,← hw,show a*x-a*y-box n*(box m*a*z) =
    a*(x-y-box (n+m)*z) by rw [add];ring,abs_mul]
  exact (mul_le_mul q.1 hz (abs_nonneg _) (pos _).le).trans
    (by rw [add,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (pos m).ne',one_mul])

lemma sum_bound {I : Type} [Fintype I] {x y : I → ℝ}
    (hc : (Fintype.card I:ℝ) ≤ box k)
    (h : ∀ i, Close (n+k) (x i) (y i)) :
    Close n (∑ i, x i) (∑ i, y i) := by
  unfold Close at h
  choose z hz using h
  refine ⟨(2:ℤ)^k * ∑ i, z i,?_⟩
  have he : box n * (((2:ℤ)^k * ∑ i, z i : ℤ) : ℝ) =
      ∑ i, box (n+k) * z i := by
    rw [← Finset.mul_sum,add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sum,mul_assoc]
    rfl
  rw [he,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun i _ => hz i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (inv_pos.mpr (pos (n+k))).le).trans
  rw [add,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (pos k).ne',one_mul]

lemma zero_of_equal (n : ℕ) (h : x = y) : Close n x y := h ▸ Close.refl n _

lemma round (x : ℝ) (m : ℕ) {b : ℕ} (h : |x| ≤ box b) :
    ∃ y, Short (m+b+1) y ∧ |x-y| ≤ (box m)⁻¹ := by
  let z := ⌊box m * x⌋
  let y := (z:ℝ)/box m
  have hm := pos m
  have he : box m * y = z := mul_div_cancel₀ _ hm.ne'
  have ha : |x-y| ≤ (box m)⁻¹ := by
    rw [← one_div,le_div_iff₀ hm,mul_comm,← abs_of_pos hm,← abs_mul,
      mul_sub,he,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [show box m * x < (z:ℝ) + 1 from Int.lt_floor_add_one _]
  refine ⟨y,⟨?_,?_⟩,ha⟩
  · have hb : (box m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (base _)
    calc
      _ ≤ |x| + |x-y| := by simpa using abs_sub (x) (x-y)
      _ ≤ box b + box b := add_le_add h (ha.trans (hb.trans (base b)))
      _ ≤ box (m+b+1) := by rw [add (m+b) 1,one]; linarith [mono (Nat.le_add_left b m)]
  obtain ⟨t,ht⟩ := increase (show m ≤ m+b+1 by omega)
  exact ⟨t*z,by rw [ht,Int.cast_mul,← he];ring⟩


end
end Dyad
