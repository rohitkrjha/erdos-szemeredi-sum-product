import Mathlib

/- Dyadic scalars and simultaneous real and congruence errors. Exponents are measured in bits. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Dyad
noncomputable section
open Classical
open Real (log exp)


def box (n : ℕ) := (2:ℝ)^n
lemma pos (n : ℕ) : 0 < box n := by unfold box; positivity
lemma base (n : ℕ) : 1 ≤ box n := one_le_pow₀ (by norm_num)
@[simp] lemma zero : box 0 = 1 := by simp [box]
@[simp] lemma one : box 1 = 2 := by simp [box]
lemma add (m n : ℕ) : box (m+n) = box m * box n := pow_add .. 
lemma mul (m n : ℕ) : box (m*n) = (box m)^n := pow_mul ..
lemma expo (n : ℕ) : exp (log 2*n) = box n := by
  rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rfl

variable {m n k a b : ℕ} {x y z u v : ℝ}
lemma mono (h : m ≤ n) : box m ≤ box n :=
  pow_le_pow_right₀ (by norm_num) h
lemma antitone (h : m ≤ n) : (box n)⁻¹ ≤ (box m)⁻¹ :=
  (inv_le_inv₀ (pos n) (pos m)).mpr (mono h)

lemma unbounded (x : ℝ) : ∃ n : ℕ, x ≤ box n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ)<2)
  exact ⟨n,hn.le⟩

lemma increase (h : m ≤ n) : ∃ t : ℤ, box n = box m * t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨2^k,by rw [add];simp [box]⟩

def Short (n : ℕ) (x : ℝ) := |x| ≤ box n ∧ ∃ z : ℤ, box n * x = z

lemma Short.mono (h : Short n x) (hn : n ≤ m) : Short m x := by
  obtain ⟨i,hi⟩ := h.2
  obtain ⟨t,ht⟩ := increase hn
  exact ⟨h.1.trans (Dyad.mono hn),i*t,by rw [Int.cast_mul,ht,← hi];ring⟩

lemma Short.prod (h : Short n x) (g : Short m y) : Short (n+m) (x*y) := by
  obtain ⟨i,hi⟩ := h.2
  obtain ⟨j,hj⟩ := g.2
  refine ⟨?_,i*j,?_⟩
  · rw [abs_mul,add]
    exact mul_le_mul h.1 g.1 (abs_nonneg _) (pos _).le
  rw [add,Int.cast_mul,← hi,← hj]
  ring

lemma Short.one (n : ℕ) : Short n 1 :=
  ⟨by simpa using base n,2^n,by simp [box]⟩

def Close (n : ℕ) (x y : ℝ) :=
  ∃ z : ℤ, |x - y - box n * z| ≤ (box n)⁻¹

lemma Close.refl (n : ℕ) (x : ℝ) : Close n x x :=
  ⟨0,by simpa using (inv_pos.mpr (pos n)).le⟩

lemma Close.mono (h : Close n x y) (k : m ≤ n) : Close m x y := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨t,ht⟩ := increase k
  refine ⟨t*z,?_⟩
  rw [Int.cast_mul,← mul_assoc,← ht]
  exact hz.trans (antitone k)

lemma merge {x y z : ℝ} (ha : m+1 ≤ n)
    (h : Close n x y) (g : Close n y z) : Close m x z := by
  obtain ⟨a,h⟩ := h.mono ha
  obtain ⟨b,g⟩ := g.mono ha
  rw [add,one,mul_inv_rev] at h g
  refine ⟨2*(a+b),?_⟩
  rw [Int.cast_mul,Int.cast_ofNat,Int.cast_add,show
    x-z-box m*(2*(a+b:ℝ)) = (x-y-box m*2*a)+(y-z-box m*2*b) by ring]
  exact (abs_add_le ..).trans ((add_le_add h g).trans (by linarith))


end
end Dyad
