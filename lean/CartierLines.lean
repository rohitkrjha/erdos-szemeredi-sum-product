import PolynomialVectors
import Mathlib

/- Keeping the last residue class of exponents modulo a power
of the characteristic commutes with all integer shifts. -/
set_option autoImplicit false
set_option maxHeartbeats 960000
namespace CartierLines
noncomputable section
open Classical Polynomial PolynomialVectors

variable {K V : Type} [Field K] {p s P d b : ℕ} [Fact p.Prime] [CharP K p]

def Kept (P : ℕ) (f u : K[X]) :=
  ∀ (t : ℤ) (j : ℕ), (taylor (t:K) u).coeff j =
    (taylor (t:K) f).coeff (j*P+(P-1))

omit [Fact p.Prime] [CharP K p] in
lemma short {f : K[X]} (h : f.natDegree < P) : Kept P f (C (f.coeff (P-1))) := by
  intro t j
  rw [taylor_C]
  cases j with
  | zero =>
    rw [coeff_C_zero,zero_mul,zero_add]
    by_cases he : f.natDegree = P-1
    · have hl := leadingCoeff_taylor (t:K) f
      unfold leadingCoeff at hl
      rw [natDegree_taylor,he] at hl
      exact hl.symm
    rw [coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega)]
  | succ j =>
    rw [coeff_C,ite_eq_right (Nat.succ_ne_zero _),coeff_eq_zero_of_natDegree_lt]
    rw [natDegree_taylor,Nat.succ_mul]
    omega

lemma more {f u : K[X]} (h : Kept (p^s) f u) :
    Kept (p^s) (X^(p^s)*f) (X*u) := by
  intro t j
  have ht : (t:K)^(p^s) = t := (iterateFrobenius_def p s (t:K)).symm.trans
    (map_intCast (iterateFrobenius K p s) _)
  have hp : 0 < p^s := pow_pos (Fact.out : Nat.Prime p).pos _
  rw [taylor_mul,taylor_mul,taylor_pow,taylor_X,add_pow_char_pow,← map_pow,ht,
    add_mul,add_mul,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,h t j]
  cases j with
  | zero =>
    rw [zero_mul,zero_add,coeff_X_mul_zero,coeff_X_pow_mul',ite_eq_right (by omega)]
  | succ j =>
    have he : (j+1)*p^s + (p^s-1) = j*p^s+(p^s-1)+p^s := by rw [Nat.succ_mul]; omega
    rw [he,coeff_X_pow_mul,coeff_X_mul,h t j]

lemma monomial_keep (p s : ℕ) [Fact p.Prime] [CharP K p] (a : K) (n : ℕ) :
    ∃ u, Kept (p^s) (X^n*C a) u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < p^s
    · refine ⟨_,short (lt_of_le_of_lt natDegree_mul_le ?_)⟩
      rwa [natDegree_X_pow,natDegree_C,add_zero]
    have hp := pow_pos (Fact.out : Nat.Prime p).pos s
    obtain ⟨u,hu⟩ := ih (n-p^s) (by omega)
    have hh := more hu
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (le_of_not_gt hlt)] at hh
    exact ⟨_,hh⟩

theorem keep (p s : ℕ) [Fact p.Prime] [CharP K p] (f : K[X]) :
    ∃ u, Kept (p^s) f u := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    refine ⟨u+v,fun t j => ?_⟩
    rw [map_add,map_add (taylor (t:K)) f g,coeff_add,coeff_add,hu,hv]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comm]
    exact monomial_keep p s a n

lemma limited {f u : K[X]} (h : Kept P f u) (hP : 0 < P) (hf : f.natDegree ≤ d*P+(P-1)) :
    u.natDegree ≤ d := by
  by_contra! he
  have ht := h 0 u.natDegree
  rw [Int.cast_zero,taylor_zero,taylor_zero] at ht
  have hh := Nat.mul_lt_mul_of_pos_right he hP
  have hu : u ≠ 0 := fun h0 => by rw [h0,natDegree_zero] at he; omega
  exact (leadingCoeff_ne_zero.mpr hu) (ht.trans (coeff_eq_zero_of_natDegree_lt (by omega)))

def focus (P : ℕ) (t : ℤ) (w : V → K[X]) :=
  fun i => (X - C (t:K))^(P-1) * w i

lemma focused {t : ℤ} {u w : V → K[X]} (hu : ∀ i, Kept P (focus P t w i) (u i)) :
    atWord (t:K) 0 u = atWord (t:K) 0 w := by
  funext i
  rw [atWord,atWord,hu i t,focus,taylor_mul,taylor_pow,map_sub,taylor_C,taylor_X,
    add_sub_cancel_right,zero_mul,coeff_X_pow_mul]

theorem compress (p s : ℕ) [Fact p.Prime] [CharP K p] (t : ℤ)
    (w : V → K[X]) (hw : ∀ i, (w i).natDegree ≤ d*p^s) :
    ∃ u : V → K[X], (∀ i, (u i).natDegree ≤ d) ∧
      atWord (t:K) 0 u = atWord (t:K) 0 w ∧
      ∀ (x : ℤ) (U : Submodule K (V → K)) (b : ℕ),
        (∀ j < b*p^s, atWord (x:K) j w ∈ U) →
          ∀ h < b, atWord (x:K) h u ∈ U := by
  choose u hu using fun i => keep p s (focus (p^s) t w i)
  have hp := pow_pos (Fact.out : Nat.Prime p).pos s
  refine ⟨u,fun i => limited (hu i) hp ?_, focused hu,?_⟩
  · unfold focus
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow,natDegree_X_sub_C,mul_one,add_comm]
    exact Nat.add_le_add_right (hw i) _
  intro x U b h h₁ hh
  have he : atWord (x:K) h₁ u =
      atWord (x:K) (h₁*p^s + (p^s-1)) (focus (p^s) t w) :=
    funext fun i => hu i x h₁
  rw [he]
  have ht := Nat.mul_le_mul_right (p^s) (Nat.succ_le_of_lt hh)
  rw [Nat.succ_mul] at ht
  unfold focus
  exact product_inside _ _ (fun j hj => h j (by omega))

end
end CartierLines
