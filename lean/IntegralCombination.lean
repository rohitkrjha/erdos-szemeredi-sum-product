import Mathlib

/- A rational projection with bounded coefficients. The same coefficients
work simultaneously for every entry of an arbitrary integer array. -/
set_option autoImplicit false
set_option maxHeartbeats 580000
namespace IntegralCombination
noncomputable section
open Classical Finset
variable {b : Type} {g : b → ℕ} {e : ℕ}

lemma lcm_power {a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) (k : ℕ) :
    Nat.lcm a c ^ k = Nat.lcm (a ^ k) (c ^ k) := by
  apply Nat.eq_of_factorization_eq (pow_ne_zero k (Nat.lcm_ne_zero ha hc))
    (Nat.lcm_ne_zero (pow_ne_zero k ha) (pow_ne_zero k hc))
  intro p
  rw [Nat.factorization_pow, Nat.factorization_lcm ha hc,
    Nat.factorization_lcm (pow_ne_zero k ha) (pow_ne_zero k hc),
    Nat.factorization_pow, Nat.factorization_pow]
  simp only [Finsupp.smul_apply, Finsupp.sup_apply, smul_eq_mul]
  exact mul_max_of_nonneg _ _ (Nat.zero_le k)

lemma split {a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) :
    ((Nat.lcm a c : ℕ):ℚ)⁻¹ =
    (a.gcdB c : ℚ) * (a:ℚ)⁻¹ + (a.gcdA c : ℚ) * (c:ℚ)⁻¹ := by
  have hs : (a.gcd c : ℚ) = (a:ℚ) * a.gcdA c + (c:ℚ) * a.gcdB c := by
    exact_mod_cast Nat.gcd_eq_gcd_ab a c
  have ht : (a.gcd c : ℚ) * a.lcm c = (a:ℚ) * c := by
    exact_mod_cast Nat.gcd_mul_lcm a c
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have hl : (a.lcm c : ℚ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero ha hc
  field_simp
  rw [hs] at ht
  linarith only [ht]

lemma raw (hg : ∀ i, 0 < g i) (e : ℕ) (s : Finset b) :
    ∃ (z : ℤ) (r : b → ℤ), (((s.lcm g)^e:ℕ):ℚ)⁻¹ =
      (z:ℚ) + ∑ i ∈ s, (r i : ℚ) * ((g i^e:ℕ):ℚ)⁻¹ := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun _ => 0,by simp⟩
  | @insert j s hn ih =>
    obtain ⟨z,r,hr⟩ := ih
    have hj := (hg j).ne'
    have hs : s.lcm g ≠ 0 := lcm_ne_zero_iff.mpr fun i _ => (hg i).ne'
    let u := (g j^e).gcdA (s.lcm g^e)
    let v := (g j^e).gcdB (s.lcm g^e)
    refine ⟨u*z,fun i => if i=j then v else u*r i,?_⟩
    rw [lcm_insert,lcm_eq_nat_lcm,lcm_power hj hs,
      split (pow_ne_zero e hj) (pow_ne_zero e hs),hr,sum_insert hn]
    simp only [↓reduceIte]
    have he : ∑ i ∈ s, ((if i = j then v else u*r i : ℤ):ℚ) *
        ((g i^e:ℕ):ℚ)⁻¹ = u * ∑ i ∈ s, (r i : ℚ) * ((g i^e:ℕ):ℚ)⁻¹ := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_right (show i ≠ j from fun e => hn (e ▸ hi)),Int.cast_mul,mul_assoc]
    rw [he,Int.cast_mul]
    unfold u v
    ring

variable [Fintype b]

/-- Projection denominator and absolute size below one. -/
structure Coeff (g : b → ℕ) (e : ℕ) where
  a : b → ℚ
  mem : ∀ i, a i ∈ Set.Ico (0:ℚ) 1
  whole : ∀ i, ∃ u : ℤ, a i * ((g i ^ e : ℕ):ℚ) = u
  remainder : ∃ z : ℤ, (((univ.lcm g)^e:ℕ):ℚ)⁻¹ = (z:ℚ) + ∑ i, a i

lemma exists_coeff (hg : ∀ i, 0 < g i) (e : ℕ) : Nonempty (Coeff g e) := by
  obtain ⟨z,r,hr⟩ := raw hg e univ
  let q := fun i => (r i : ℚ) * ((g i^e:ℕ):ℚ)⁻¹
  refine ⟨fun i => Int.fract (q i),fun _ => ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,?_,?_⟩
  · intro i
    refine ⟨r i - ⌊q i⌋ * (g i ^ e : ℕ),?_⟩
    have hp : ((g i ^ e : ℕ):ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero e (hg i).ne'
    rw [Int.fract,sub_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
    simp only [q,inv_mul_cancel_right₀ hp]
  · refine ⟨z + ∑ i, ⌊q i⌋,?_⟩
    rw [hr, Int.cast_add, Int.cast_sum, add_assoc,add_comm (∑ _, _),← sum_add_distrib]
    simp only [Int.fract_add_floor,q]

def denom (g : b → ℕ) (e : ℕ) := univ.lcm g ^ e

lemma denom_pos (hg : ∀ i, 0 < g i) (e : ℕ) : 0 < denom g e := by
  exact pow_pos (Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i _ => (hg i).ne')) _

lemma log_denom (g : b → ℕ) (e : ℕ) : Real.log (denom g e) = e * Real.log (univ.lcm g : ℕ) := by
  rw [denom,Nat.cast_pow,Real.log_pow]

lemma Coeff.project (c : Coeff g e) (x : ℤ) (y : b → ℤ)
    (hy : ∀ i, (g i : ℤ)^e ∣ y i) :
    ∃ t : ℤ, (denom g e : ℚ)⁻¹ * x + ∑ i, c.a i * ((y i : ℚ)-x) = t := by
  choose u hu using c.whole
  choose d hd using hy
  obtain ⟨z,hz⟩ := c.remainder
  refine ⟨z*x + ∑ i, u i*d i,?_⟩
  have he (i : b) : c.a i * (y i : ℚ) = ((u i*d i : ℤ):ℚ) := by
    rw [hd,Int.cast_mul,Int.cast_mul,← mul_assoc,← hu]
    simp
  rw [denom,hz,add_mul,sum_mul,Int.cast_add,Int.cast_mul,Int.cast_sum,add_assoc,← sum_add_distrib]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by rw [mul_sub,he];ring)

lemma Coeff.abs_le (c : Coeff g e) (i : b) : |(c.a i:ℝ)| ≤ 1 := by
  obtain ⟨hl,hu⟩ := c.mem i
  rw [abs_of_nonneg (by exact_mod_cast hl : (0:ℝ) ≤ (c.a i:ℝ))]
  exact_mod_cast hu.le

end
end IntegralCombination
