import SignedSubset

/- The alphabet embeds into a larger set. We may therefore choose the
two level sizes independently of its cardinality, and realize both
one-sided logarithmic inequalities with no rounding term. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {d c x : ℝ} {n k r s : ℕ}

lemma level_card (n k : ℕ) : Nat.card (Level n k) = n.choose k := by
  rw [Nat.card_eq_fintype_card]
  unfold Level
  rw [Fintype.card_finset_len,Fintype.card_fin]

lemma level_live (h : k ≤ n) : Nonempty (Level n k) := by
  have hh : 0 < Nat.card (Level n k) := by rw [level_card]; exact Nat.choose_pos h
  exact (Nat.card_pos_iff.mp hh).1

lemma level_size_succ {r s : ℕ} :
    (Nat.card (Level (r+s) (r+1)):ℝ) * (r+1) = (Nat.card (Level (r+s) r):ℝ) * s := by
  rw [level_card,level_card]
  exact_mod_cast (show (r+s).choose (r+1) * (r+1) = (r+s).choose r * s by
    rw [Nat.choose_succ_right_eq,Nat.add_sub_cancel_left])

lemma level_size_pred (hr : 0 < r) :
    (Nat.card (Level (r+s) (r-1)):ℝ) * (s+1) = (Nat.card (Level (r+s) r):ℝ) * r := by
  rw [level_card,level_card]
  have h := Nat.choose_succ_right_eq (r+s) (r-1)
  rw [show r-1+1 = r by omega, show r+s-(r-1) = s+1 by omega] at h
  exact_mod_cast h.symm

lemma adjacent_sizes (n : ℕ) (hx : 0 < x) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ n ≤ r+s ∧ (s:ℝ) ≤ x*(r+1) ∧ x*r ≤ s+1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/x)
  let r := m+n+1
  have hr : 1 < x*r := by
    rw [mul_comm]
    exact (div_lt_iff₀ hx).mp (hm.trans_le (Nat.cast_le.mpr (by unfold r;omega)))
  refine ⟨r,⌊x*r⌋₊,by unfold r;omega,Nat.floor_pos.mpr hr.le,by unfold r;omega,?_,
    (Nat.lt_floor_add_one _).le⟩
  linarith only [Nat.floor_le (by positivity : 0 ≤ x*r),hx]


lemma level_logits (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (ha : (s:ℝ) ≤ exp (c/d)*(r+1)) (hb : exp (c/d)*r ≤ s+1) :
    d * log (Nat.card (Level (r+s) (r+1))) ≤
      d * log (Nat.card (Level (r+s) r)) + c ∧
    d * log (Nat.card (Level (r+s) (r-1))) ≤
      d * log (Nat.card (Level (r+s) r)) - c := by
  let L (k : ℕ) : ℝ := Nat.card (Level (r+s) k)
  have hl (k : ℕ) (h : k ≤ r+s) : 0 < L k := by
    unfold L
    rw [level_card]
    exact Nat.cast_pos.mpr (Nat.choose_pos h)
  have h0 := hl r (by omega)
  have a : L (r+1) ≤ L r * exp (c/d) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < r+1)
    rw [mul_assoc (L r)]
    exact (level_size_succ (r:=r) (s:=s)).le.trans (mul_le_mul_of_nonneg_left ha h0.le)
  have b : L (r-1) * exp (c/d) ≤ L r := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr : (0:ℝ)<r)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb (hl (r-1) (by omega)).le).trans
      (level_size_pred (s:=s) hr).le
  have h1 := Real.log_le_log (hl (r+1) (by omega)) a
  have h2 := Real.log_le_log (mul_pos (hl (r-1) (by omega)) (Real.exp_pos _)) b
  rw [Real.log_mul h0.ne' (Real.exp_pos _).ne',Real.log_exp] at h1
  rw [Real.log_mul (hl _ (by omega)).ne' (Real.exp_pos _).ne',Real.log_exp] at h2
  change d*log (L (r+1)) ≤ d*log (L r)+c ∧ d*log (L (r-1)) ≤ d*log (L r)-c
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h1 hd.le,
    mul_le_mul_of_nonneg_left h2 hd.le,mul_div_cancel₀ c hd.ne']


end
end Ledger
