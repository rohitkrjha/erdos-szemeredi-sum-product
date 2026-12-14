import Mathlib

/- Chapter 8. §8.4. Approximation modulo even integers and the dyadic error budget. A difference of exactly one cannot have error less than one. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

def Near (ε x y : ℝ) := ∃ z : ℤ, |x-y-2*z| ≤ ε
def err (n : ℕ) : ℝ := ((2:ℝ)^n)⁻¹
lemma err_pos (n : ℕ) : 0 < err n := by unfold err; positivity
lemma err_nonneg (n : ℕ) : 0 ≤ err n := (err_pos n).le
@[simp] lemma err_zero : err 0 = 1 := by simp [err]
lemma err_eq_zpow (n : ℕ) : err n = 2^(-(n:ℤ)) := by simp [err]
lemma err_strictAnti : StrictAnti err := fun _ _ h =>
  inv_strictAnti₀ (by positivity) (pow_lt_pow_right₀ (by norm_num) h)
lemma err_anti : Antitone err := err_strictAnti.antitone
lemma two_pow_mul_err_add (m n : ℕ) : 2^m * err (m+n) = err n := by
  rw [err,err,pow_add,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
lemma mul_err_budget {n m k c : ℕ} (a : c ≤ 2^k) (h : k + m ≤ n) : c * err n ≤ err m := by
  rw [← two_pow_mul_err_add k m]
  exact mul_le_mul (by exact_mod_cast a) (err_anti h) (err_nonneg n) (by positivity)

namespace Near
variable {ε δ x y z : ℝ}
lemma of_abs (h : |x-y| ≤ ε) : Near ε x y := ⟨0,by simpa using h⟩
lemma refl (x : ℝ) : Near 0 x x := of_abs (by simp)
lemma mono (h : Near ε x y) (i : ε ≤ δ) : Near δ x y := ⟨_,h.choose_spec.trans i⟩
lemma relax {n m : ℕ} (h : Near (err n) x y) (a : m ≤ n) : Near (err m) x y :=
  h.mono (err_anti a)
@[symm] lemma symm (h : Near ε x y) : Near ε y x := by
  obtain ⟨i,h⟩ := h
  refine ⟨-i,?_⟩
  rw [Int.cast_neg,show y-x-2* -(i:ℝ) = -(x-y-2*i) by ring,abs_neg]
  exact h
lemma add {x' y' : ℝ} (h : Near ε x y) (a : Near δ x' y') :
    Near (ε+δ) (x+x') (y+y') := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,a⟩ := a
  refine ⟨u+v,?_⟩
  rw [Int.cast_add,show x+x'-(y+y')-2*((u:ℝ)+v) = (x-y-2*u)+(x'-y'-2*v) by ring]
  exact (abs_add_le ..).trans (add_le_add h a)
lemma trans (h : Near ε x y) (a : Near δ y z) : Near (ε+δ) x z := by
  obtain ⟨u,e⟩ := h.add a
  exact ⟨u,by rwa [show x+y-(y+z) = x-z by ring] at e⟩
lemma trans_budget {m n k : ℕ} (h : Near (err m) x y) (a : Near (err n) y z)
    (hm : k < m) (hn : k < n) : Near (err k) x z := by
  have e : err (k+1)+err (k+1) = err k := by
    simpa [two_mul,add_comm 1 k] using two_pow_mul_err_add 1 k
  exact ((h.relax hm).trans (a.relax hn)).mono e.le
lemma diag (h : Near ε x y) (e : x = 1+y) : 1 ≤ ε := by
  obtain ⟨u,h⟩ := h
  rw [e,add_sub_cancel_right] at h
  have a : (1:ℤ) ≤ |1-2*u| := by rw [le_abs]; omega
  exact le_trans (by exact_mod_cast a) h

variable {I : Type*} {s : Finset I} {a f g : I → ℝ}
lemma sum (h : ∀ i ∈ s, Near (a i) (f i) (g i)) :
    Near (∑ i ∈ s, a i) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using refl 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    simp only [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)
lemma sum_budget {n m k : ℕ} (h : ∀ i ∈ s, Near (err n) (f i) (g i))
    (hc : s.card ≤ 2^k) (hm : k + m ≤ n) :
    Near (err m) (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  (Near.sum h).mono (by simpa using mul_err_budget hc hm)
end Near

end SumProductProof

end

