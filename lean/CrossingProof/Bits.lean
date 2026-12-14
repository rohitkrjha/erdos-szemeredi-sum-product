import CrossingProof.Replacement

/- Chapter 8. §8.2. Magnitude and divisibility for signed exponents. The estimates include negative scales. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

def Below (k : ℤ) (x : ℝ) := |x| ≤ (2:ℝ)^k
def Above (k : ℤ) (x : ℝ) := ∃ u : ℤ, x = (2:ℝ)^k * u

variable {k l : ℤ} {x y : ℝ} {n : ℕ} {I : Type} [Fintype I] {f : I → ℝ}

namespace Below

lemma mono (a : Below k x) (h : k ≤ l) : Below l x :=
  le_trans a (zpow_le_zpow_right₀ (by norm_num) h)

lemma zero (k) : Below k 0 := by unfold Below;rw [abs_zero];positivity
lemma pow (k) : Below k ((2:ℝ)^k) := (abs_of_pos (by positivity : (0:ℝ)<2^k)).le
lemma int {z : ℤ} (h : |z| ≤ 2^n) : Below n z := by
  rw [Below,zpow_natCast];exact_mod_cast h

lemma add (a : Below k x) (b : Below k y) : Below (k+1) (x+y) := by
  rw [Below,zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one,mul_two]
  exact (abs_add_le ..).trans (add_le_add a b)

lemma sub (a : Below k x) (b : Below k y) : Below (k+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add (by rwa [Below,abs_neg])

lemma mul (a : Below k x) (b : Below l y) : Below (k+l) (x*y) := by
  rw [Below,abs_mul,zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  exact mul_le_mul a b (abs_nonneg _) (by positivity)

lemma sum (a : ∀ i, Below k (f i)) (b : Fintype.card I ≤ 2^n) :
    Below (↑n+k) (∑ i, f i) := by
  rw [Below,zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_natCast]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_card_nsmul _ _ ((2:ℝ)^k) (fun i _ => a i)).trans
  rw [Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast b) (by positivity)

end Below

namespace Above

lemma mono (a : Above k x) (h : l ≤ k) : Above l x := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨n,rfl⟩ := Int.le.dest h
  refine ⟨2^n*u,?_⟩
  simp [zpow_add₀ (by norm_num : (2:ℝ)≠0),mul_assoc]

lemma zero (k) : Above k 0 := ⟨0,by simp⟩
lemma pow (k) : Above k ((2:ℝ)^k) := ⟨1,by simp⟩
lemma int (x : ℤ) : Above 0 x := ⟨x,by simp⟩

lemma add (h : Above k x) (a : Above k y) : Above k (x+y) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := a
  exact ⟨r+s,by simp [mul_add]⟩

lemma sub (h : Above k x) (a : Above k y) : Above k (x-y) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := a
  exact ⟨r-s,by simp [mul_sub]⟩

lemma mul (h : Above k x) (a : Above l y) : Above (k+l) (x*y) := by
  obtain ⟨r,rfl⟩ := h
  obtain ⟨s,rfl⟩ := a
  refine ⟨r*s,?_⟩
  rw [Int.cast_mul,zpow_add₀ (by norm_num : (2:ℝ)≠0),mul_mul_mul_comm]

lemma sum (h : ∀ i, Above k (f i)) : Above k (∑ i, f i) := by
  choose u e using h
  exact ⟨∑ i, u i,by simp [e,Finset.mul_sum]⟩

lemma strip (h : Above k x) (b : Below (k+n) x) : ∃ z : ℤ, |z| ≤ 2^n ∧ x = (2:ℝ)^k * z := by
  obtain ⟨z,rfl⟩ := h
  refine ⟨z,?_,rfl⟩
  have p : (0:ℝ)<2^k := by positivity
  rw [Below,abs_mul,abs_of_pos p,zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_natCast] at b
  exact_mod_cast (mul_le_mul_iff_right₀ p).mp b

end Above

end SumProductProof.Patch

end

