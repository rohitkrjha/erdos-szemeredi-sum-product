import ResidueCharts

/- Exponential bounds for the variable radix and the auxiliary integers. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace IntegerScales
noncomputable section
open Classical Finset ResidueCharts

variable {A n m K L : ℕ} {W : ℝ}

def base (W : ℝ) (K : ℕ) := ⌈Real.exp (W / K)⌉₊
def digits (A K : ℕ) := A*K+1
def aux (A n : ℕ) := A+n+1
def scale (r A : ℕ) (W : ℝ) := 100*((r:ℝ)+1)*A*W

lemma pos (W : ℝ) (K : ℕ) : 0 < base W K := Nat.ceil_pos.mpr (Real.exp_pos _)

lemma base_large (hK : 0 < K) (hW : (K:ℝ) ≤ W) :
    Real.exp (W/K) ≤ (base W K : ℝ) ∧ (1:ℝ)+base W K ≤ Real.exp (3*(W/K)) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hw : (1:ℝ) ≤ W/K := (one_le_div hk).mpr hW
  refine ⟨Nat.le_ceil _,?_⟩
  have he := Real.add_one_le_exp (W/K)
  have he' := Real.add_one_le_exp (2*(W/K))
  have h := Nat.ceil_lt_add_one (Real.exp_pos (W/K)).le
  rw [show 3*(W/K)=W/K+2*(W/K) by ring,Real.exp_add]
  unfold base
  nlinarith

lemma fits {z : ℤ} (hK : 0 < K) (hW : (K:ℝ) ≤ W) (hz : |(z:ℝ)| ≤ Real.exp (A*W)) :
    |z| < (base W K:ℤ)^digits A K := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hw : (1:ℝ) ≤ W/K := (one_le_div hk).mpr hW
  have h : A*W < (digits A K:ℝ) * (W/K) := by
    unfold digits
    push_cast
    rw [add_mul,one_mul,mul_assoc,mul_div_cancel₀ _ hk.ne']
    linarith
  have h' := (Real.exp_lt_exp.mpr h)
  rw [Real.exp_nat_mul (W/K)] at h'
  have h'' := (hz.trans_lt h').trans_le
    (pow_le_pow_left₀ (Real.exp_pos _).le (base_large hK hW).1 _)
  exact_mod_cast h''

lemma digit_le (hA : 0 < A) (hK : 0 < K) : digits A K ≤ 2*A*K := by
  unfold digits
  have h := Nat.mul_pos hA hK
  rw [mul_assoc]
  omega

lemma aux_large (A n : ℕ) : A ≤ aux A n ∧ n ≤ aux A n ∧ 0 < aux A n := by
  unfold aux
  omega

lemma aux_fits {z : ℤ} (hK : 0 < K) (hW : (K:ℝ) ≤ W)
    (hg : 0 < z) (hlog : Real.log z ≤ n*W) (A : ℕ) :
    |z| < (base W K:ℤ)^digits (aux A n) K := by
  have hz : 0 < (z:ℝ) := by exact_mod_cast hg
  apply fits hK hW
  rw [abs_of_pos hz,← Real.log_le_iff_le_exp hz]
  exact hlog.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (aux_large A n).2.1) ((Nat.cast_nonneg _).trans hW))

lemma aux_fits' {z : ℤ} (hK : 0 < K) (hW : (K:ℝ) ≤ W)
    (hm : (m:ℝ)+2 ≤ W) (hz : |(z:ℝ)| ≤ (m+2)*Real.exp (A*W)) (n : ℕ) :
    |z| < (base W K:ℤ)^digits (aux A n) K := by
  apply fits hK hW
  refine hz.trans ?_
  have hw : 0 ≤ W := (Nat.cast_nonneg _).trans hW
  have he : (m:ℝ)+2 ≤ Real.exp W := hm.trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp W))
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,aux]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hw]

lemma scale_ge {r : ℕ} (hA : 0 < A) (hW : 0 ≤ W) : W ≤ scale r A W := by
  have ha : (1:ℝ) ≤ A := by exact_mod_cast hA
  exact le_mul_of_one_le_left hW (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) r]) ha)

lemma z_bound {r : ℕ} {z : ℤ} (hK : 0 < K) (hW : (K:ℝ) ≤ W) (hA : 0 < A)
    (hz : |z| ≤ base W K) : |(z:ℝ)| ≤ Real.exp (3*(scale r A W / K)) := by
  have hz1 : |(z:ℝ)| ≤ base W K := by exact_mod_cast hz
  refine (hz1.trans (le_add_of_nonneg_left zero_le_one)).trans ((base_large hK hW).2.trans ?_)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (scale_ge hA ((Nat.cast_nonneg _).trans hW)) (by positivity)) (by norm_num))

end
end IntegerScales
