import Mathlib

/- Arithmetic of truncated Witt vectors and coordinate changes. -/
set_option autoImplicit false
set_option maxHeartbeats 620000

namespace WittTools
noncomputable section
open Classical Finset
variable {p s n : ℕ} [Fact p.Prime]
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

abbrev W := TruncatedWittVector
abbrev cut (p n : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :=
  (WittVector.truncate n : WittVector p A →+* W p n A)

lemma send_cut (f : A →+* B) (z : WittVector p A) :
    (TruncatedWittVector.mk p fun i => f (((cut p n A) z).coeff i)) =
      cut p n B (WittVector.map f z) := by
  ext j
  simp [cut]

def change (p n : ℕ) [Fact p.Prime] (f : A →+* B) : W p n A →+* W p n B where
  toFun x := TruncatedWittVector.mk p (fun j => f (x.coeff j))
  map_zero' := by ext; simp
  map_one' := by
    have he := send_cut (p := p) (n := n) f 1
    rw [map_one,map_one,map_one] at he
    exact he
  map_add' := by
    intro x y
    obtain ⟨u,rfl⟩ := WittVector.truncate_surjective p n A x
    obtain ⟨v,rfl⟩ := WittVector.truncate_surjective p n A y
    rw [← map_add]
    exact (send_cut (n := n) f _).trans (by rw [map_add,map_add,← send_cut,← send_cut])
  map_mul' := by
    intro x y
    obtain ⟨u,rfl⟩ := WittVector.truncate_surjective p n A x
    obtain ⟨v,rfl⟩ := WittVector.truncate_surjective p n A y
    rw [← map_mul]
    exact (send_cut (n := n) f _).trans (by rw [map_mul,map_mul,← send_cut,← send_cut])

lemma change_apply (f : A →+* B) (x : W p n A) (j : Fin n) :
    (change p n f x).coeff j = f (x.coeff j) := rfl

attribute [simp] change_apply

def digit (p n : ℕ) [Fact p.Prime] (j : ℕ) (a : A) : W p n A :=
  cut p n A ((WittVector.verschiebung^[j]) (WittVector.teichmuller p a))

open WittVector (verschiebung frobenius teichmuller)

lemma digit_full (p : ℕ) [Fact p.Prime] (j : ℕ) (a : A) (i : ℕ) :
    ((verschiebung^[j]) (teichmuller p a)).coeff i = if i = j then a else 0 := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => simp
    | succ i => simp only [WittVector.verschiebung_coeff_succ,ih,Nat.succ_inj]

lemma coeff_digit (p n : ℕ) [Fact p.Prime] (j : ℕ) (a : A) (i : Fin n) :
    (digit p n j a).coeff i = if i.val = j then a else 0 := by
  rw [digit,cut,WittVector.coeff_truncate,digit_full]

lemma digit_zero (p n : ℕ) [Fact p.Prime] (j : ℕ) : digit p n j (0:A) = 0 := by
  ext i
  simp [coeff_digit]

lemma digit_over {j : ℕ} (h : n ≤ j) (a : A) : digit p n j a = 0 := by
  ext i
  simp [coeff_digit,ne_of_lt (i.isLt.trans_le h)]

lemma digit_sum_full (p : ℕ) [Fact p.Prime] (a : Fin n → A) (S : Finset (Fin n)) (k : ℕ) :
    (∑ j ∈ S, (verschiebung^[j.val]) (teichmuller p (a j))).coeff k =
    ∑ j ∈ S, if k = j.val then a j else 0 := by
  induction S using Finset.induction_on generalizing k with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,WittVector.coeff_add_of_disjoint,digit_full,ih]
    intro m
    rw [digit_full,ih]
    by_cases hm : m = i.val
    · right
      apply sum_eq_zero
      intro j hj
      exact ite_eq_right (by rw [hm]; exact fun he => hi ((Fin.ext he).symm ▸ hj))
    exact Or.inl (ite_eq_right hm)

lemma representation (x : W p n A) :
    x = ∑ j : Fin n, digit p n j.val (x.coeff j) := by
  ext i
  simp only [digit,← map_sum,cut,WittVector.coeff_truncate,digit_sum_full]
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    exact ite_eq_right (fun e => h (Fin.ext e.symm))
  · simp

lemma zero_slot (p n : ℕ) [Fact p.Prime] (a : A) : digit p n 0 a =
    cut p n A (teichmuller p a) := rfl

lemma one (p n : ℕ) [Fact p.Prime] : digit p n 0 (1:A) = 1 := by
  rw [zero_slot,map_one,map_one]

lemma change_digit (f : A →+* B) (a : A) (j : ℕ) :
    change p n f (digit p n j a) = digit p n j (f a) := by
  ext i
  rw [change_apply,coeff_digit,coeff_digit]
  split <;> simp

def base (p s : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : W p (s+1) A →+* A where
  toFun x := x.coeff 0
  map_one' := by
    rw [← one,coeff_digit]
    rfl
  map_zero' := by simp
  map_mul' := by
    intro x y
    obtain ⟨u,rfl⟩ := WittVector.truncate_surjective p (s+1) A x
    obtain ⟨v,rfl⟩ := WittVector.truncate_surjective p (s+1) A y
    rw [← map_mul,WittVector.coeff_truncate,WittVector.coeff_truncate,WittVector.coeff_truncate]
    exact WittVector.mul_coeff_zero u v
  map_add' := by
    intro x y
    obtain ⟨u,rfl⟩ := WittVector.truncate_surjective p (s+1) A x
    obtain ⟨v,rfl⟩ := WittVector.truncate_surjective p (s+1) A y
    rw [← map_add,WittVector.coeff_truncate,WittVector.coeff_truncate,WittVector.coeff_truncate]
    exact WittVector.add_coeff_zero u v

lemma base_apply (x : W p (s+1) A) : base p s A x = x.coeff 0 := rfl

variable [CharP A p]

lemma frobenius_unit (a : A) (k : ℕ) :
    (frobenius^[k]) (teichmuller p a) = teichmuller p (a^(p^k)) := by
  ext i
  rw [WittVector.iterate_frobenius_coeff]
  cases i with
  | zero => rw [WittVector.teichmuller_coeff_zero,WittVector.teichmuller_coeff_zero]
  | succ j =>
    rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),
      WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos _),zero_pow
      (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)]

lemma digit_product (i j : ℕ) (a b : A) :
    digit p n i a * digit p n j b = digit p n (i+j) (a^(p^j)*b^(p^i)) := by
  unfold digit
  rw [← map_mul,WittVector.iterate_verschiebung_mul,frobenius_unit,frobenius_unit,map_mul]

lemma scale (a : A) (x : W p n A) (i : Fin n) :
    (digit p n 0 a * x).coeff i = a^(p^i.val) * x.coeff i := by
  have he : digit p n 0 a * x =
      TruncatedWittVector.mk p (fun j : Fin n => a^(p^j.val) * x.coeff j) := by
    conv_lhs => rw [representation x,mul_sum]
    rw [representation (TruncatedWittVector.mk p (fun j : Fin n => a^(p^j.val) * x.coeff j))]
    exact sum_congr rfl fun j _ => by rw [digit_product,zero_add,pow_zero,pow_one]; rfl
  rw [he]
  rfl

def Vanish (k : ℕ) (x : W p n A) := ∀ i : Fin n, i.val < k → x.coeff i = 0

omit [CharP A p] in
lemma sum_vanish {γ : Type} {z : γ → W p n A} {k : ℕ} {s : Finset γ}
    (h : ∀ i ∈ s, Vanish k (z i)) : Vanish k (∑ i ∈ s, z i) := by
  intro j hj
  have hv (i) (hi : i ∈ s) :
      WittVector.truncate (j.val+1) (z i).out = 0 := by
    apply (WittVector.mem_ker_truncate (j.val+1) _).mpr
    intro m hm
    let a : Fin n := ⟨m,(Nat.le_of_lt_succ hm).trans_lt j.isLt⟩
    exact (TruncatedWittVector.coeff_out _ a).trans (h i hi a (lt_of_le_of_lt
      (Nat.le_of_lt_succ hm) hj))
  have hh : WittVector.truncate (j.val+1) (∑ i ∈ s, (z i).out) = 0 := by
    rw [map_sum]
    exact sum_eq_zero hv
  have he : WittVector.truncate n (∑ i ∈ s, (z i).out) = ∑ i ∈ s, z i := by
    rw [map_sum]
    exact sum_congr rfl fun i _ => by
      ext t
      rw [WittVector.coeff_truncate,TruncatedWittVector.coeff_out]
  rw [← he,WittVector.coeff_truncate]
  exact (WittVector.mem_ker_truncate _ _).mp hh _ (Nat.lt_succ_self _)

lemma Vanish.product {x y : W p n A} {k l : ℕ} (hx : Vanish k x) (hy : Vanish l y) :
    Vanish (k+l) (x*y) := by
  rw [representation x,representation y,sum_mul]
  apply sum_vanish
  intro i _
  rw [mul_sum]
  apply sum_vanish
  intro j _ r hr
  rw [digit_product,coeff_digit]
  split
  · rename_i he
    have hp' := (Fact.out : Nat.Prime p).pos
    by_cases h : i.val < k
    · rw [hx _ h,zero_pow (pow_ne_zero _ hp'.ne'),zero_mul]
    rw [hy j (by omega),zero_pow (pow_ne_zero _ hp'.ne'),mul_zero]
  rfl

lemma nil {x : W p (s+1) A} (h : base p s A x = 0) : x^(s+1) = 0 := by
  have hx : Vanish 1 x := by
    intro i hi
    have he : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))
    rw [he]
    exact h
  have hh (k : ℕ) : Vanish k (x^k) := by
    induction k with
    | zero => intro i hi; omega
    | succ k ih => rw [pow_succ]; exact ih.product hx
  ext i
  rw [hh _ i i.isLt,TruncatedWittVector.coeff_zero]

lemma divisor (x : W p (s+1) A) :
    x ∣ digit p (s+1) 0 ((x.coeff 0)^(s+1)) := by
  let y := digit p (s+1) 0 (x.coeff 0)
  have hv : base p s A (y-x) = 0 := by
    rw [map_sub,base_apply,base_apply]
    simp [y,coeff_digit]
  have hh := sub_dvd_pow_sub_pow y (y-x) (s+1)
  rw [nil hv,sub_zero,sub_sub_cancel] at hh
  simpa only [y,zero_slot,map_pow] using hh

lemma unit_of_base {x : W p (s+1) A} (h : IsUnit (x.coeff 0)) : IsUnit x := by
  obtain ⟨u,hu⟩ := h.pow (s+1)
  apply isUnit_iff_dvd_one.mpr
  apply dvd_trans (divisor x)
  refine ⟨digit p (s+1) 0 (↑u⁻¹:A),?_⟩
  rw [← hu,zero_slot,zero_slot,← map_mul,← map_mul,Units.mul_inv,map_one,map_one]
end
end WittTools
