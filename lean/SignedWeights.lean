import Mathlib

/- Signed weights for polynomial substitution. Negative weights encode divisibility. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
namespace SignedWeights
noncomputable section
open Classical Finset MvPolynomial
open Finsupp (weight)

variable {α β γ R : Type} [CommRing R] {w v : α → ℤ} {d e : ℤ}
variable {f g : MvPolynomial α R}

def Bound (w : α → ℤ) (d : ℤ) (f : MvPolynomial α R) :=
  ∀ x ∈ f.support, weight w x ≤ d

lemma Bound.mono (hf : Bound w d f) (h : d ≤ e) : Bound w e f :=
  fun x hx => (hf x hx).trans h

lemma Bound.zero (w : α → ℤ) (d : ℤ) : Bound w d (0 : MvPolynomial α R) := by
  simp [Bound]

lemma atom (w : α → ℤ) (x : α →₀ ℕ) (a : R) :
    Bound w (weight w x) (monomial x a) := by
  intro y hy
  have he := mem_support_iff.mp hy
  rw [coeff_monomial] at he
  split at he
  · rename_i h
    rw [h]
  · exact (he rfl).elim

lemma Bound.const (w : α → ℤ) (a : R) : Bound w 0 (C a) := by
  simpa using atom w 0 a

lemma Bound.var (w : α → ℤ) (i : α) : Bound w (w i) (X i : MvPolynomial α R) := by
  simpa [Finsupp.weight_single,X] using atom w (Finsupp.single i 1) (1:R)

open scoped Pointwise

lemma Bound.one (w : α → ℤ) : Bound w 0 (1 : MvPolynomial α R) := by
  simpa using Bound.const w (1:R)

lemma Bound.add (hf : Bound w d f) (hg : Bound w d g) : Bound w d (f+g) := by
  intro x hx
  exact (mem_union.mp (support_add hx)).elim (hf x) (hg x)

lemma Bound.neg (hf : Bound w d f) : Bound w d (-f) := by
  simpa only [Bound,support_neg] using hf

lemma Bound.sub (hf : Bound w d f) (hg : Bound w d g) : Bound w d (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Bound.mul (hf : Bound w d f) (hg : Bound w e g) : Bound w (d+e) (f*g) := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Finset.mem_add.mp ((support_mul f g) hx)
  rw [map_add]
  exact add_le_add (hf y hy) (hg z hz)

lemma Bound.pow (hf : Bound w d f) (n : ℕ) : Bound w (n*d) (f^n) := by
  induction n with
  | zero => simpa using (Bound.one (R := R) w)
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul hf

lemma Bound.sum {s : Finset β} {g : β → MvPolynomial α R}
    (hg : ∀ i ∈ s, Bound w d (g i)) : Bound w d (∑ i ∈ s, g i) := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (support_sum hx)
  exact hg i hi _ hx

lemma Bound.prod {s : Finset β} {g : β → MvPolynomial α R} {a : β → ℤ}
    (hg : ∀ i ∈ s, Bound w (a i) (g i)) :
    Bound w (∑ i ∈ s, a i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Bound.one (R := R) w)
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (hg i (mem_insert_self ..)).mul (ih (fun j hj => hg j (mem_insert_of_mem hj)))

lemma Bound.substitute {w' : β → ℤ} {P : α → MvPolynomial β R}
    (hf : Bound w d f) (hP : ∀ i, Bound w' (w i) (P i)) : Bound w' d (aeval P f) := by
  rw [← support_sum_monomial_coeff f,map_sum]
  apply Bound.sum
  intro x hx
  rw [aeval_monomial,algebraMap_eq]
  apply Bound.mono _ (hf x hx)
  rw [Finsupp.weight_apply,Finsupp.sum,Finsupp.prod]
  simp only [nsmul_eq_mul]
  simpa only [zero_add] using (Bound.const w' (f.coeff x)).mul
    (Bound.prod (s := x.support) (fun i _ => (hP i).pow (x i)))

lemma stat_add (w v : α → ℤ) (x : α →₀ ℕ) :
    weight (fun i => w i + v i) x = weight w x + weight v x := by
  simp [Finsupp.weight_apply,Finsupp.sum,mul_add,sum_add_distrib]

lemma stat_mul (w : α → ℤ) (x : α →₀ ℕ) (a : ℤ) :
    weight (fun i => a * w i) x = a * weight w x := by
  simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma stat_sub (w v : α → ℤ) (x : α →₀ ℕ) :
    weight (fun i => w i - v i) x = weight w x - weight v x := by
  simp [Finsupp.weight_apply,Finsupp.sum,mul_sub,sum_sub_distrib]

lemma stat_nat (u : α → ℕ) (x : α →₀ ℕ) :
    weight (fun i => (u i:ℤ)) x = ((weight u x:ℕ):ℤ) := by
  simp [Finsupp.weight_apply,Finsupp.sum]

lemma stat_single (i : α) (x : α →₀ ℕ) :
    weight (fun j => if j = i then (-1:ℤ) else 0) x = -(x i:ℤ) := by
  have he : (fun j => if j = i then (-1:ℤ) else 0) = Pi.single i (-1:ℤ) :=
    funext fun j => (Pi.single_apply ..).symm
  rw [he,Finsupp.weight_single_index,nsmul_eq_mul,mul_neg_one]

lemma Bound.mix (hf : Bound w d f) (hg : Bound v e f) :
    Bound (fun i => w i + v i) (d+e) f := by
  intro x hx
  rw [stat_add]
  exact add_le_add (hf _ hx) (hg _ hx)

lemma Bound.scale (hf : Bound w d f) {a : ℤ} (ha : 0 ≤ a) :
    Bound (fun i => a * w i) (a*d) f := by
  intro x hx
  rw [stat_mul]
  exact mul_le_mul_of_nonneg_left (hf _ hx) ha

lemma Bound.by_var (f : MvPolynomial α R) (hw : ∀ i, w i ≤ 0) : Bound w 0 f := by
  intro x _
  rw [Finsupp.weight_apply,Finsupp.sum]
  exact sum_nonpos (fun i _ => nsmul_nonpos (hw i) _)

lemma Bound.reweight (hf : Bound w d f) (hv : ∀ i, v i ≤ w i) : Bound v d f := by
  intro x hx
  apply le_trans _ (hf x hx)
  rw [Finsupp.weight_apply,Finsupp.weight_apply,Finsupp.sum,Finsupp.sum]
  exact sum_le_sum fun i _ => by
    simp only [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hv i) (Nat.cast_nonneg _)

lemma Bound.transfer {S : Type} [CommRing S] (hf : Bound w d f) (φ : R →+* S) :
    Bound w d (MvPolynomial.map φ f) := by
  intro x hx
  apply hf x
  rw [mem_support_iff,coeff_map] at hx
  exact mem_support_iff.mpr fun h => hx (by rw [h,map_zero])

lemma power_dvd_iff (i : α) (n : ℕ) :
    (X i)^n ∣ f ↔ ∀ x ∈ f.support, n ≤ x i := by
  constructor
  · rintro ⟨g,rfl⟩ x hx
    rw [X_pow_eq_monomial,mem_support_iff,coeff_monomial_mul'] at hx
    split at hx
    · exact Finsupp.single_le_iff.mp (by assumption)
    exact False.elim (hx rfl)
  intro h
  rw [← support_sum_monomial_coeff f]
  apply Finset.dvd_sum
  intro x hx
  refine ⟨monomial (x-Finsupp.single i n) (f.coeff x),?_⟩
  rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul,add_tsub_cancel_of_le
    (Finsupp.single_le_iff.mpr (h _ hx))]

lemma power_bound (i : α) (n : ℕ) :
    (X i)^n ∣ f ↔ Bound (fun j => if j = i then -1 else 0) (-(n:ℤ)) f := by
  rw [power_dvd_iff]
  simp only [Bound,stat_single,neg_le_neg_iff,Int.ofNat_le]

lemma compose (P : α → MvPolynomial β R) (Q : β → MvPolynomial γ R)
    (f : MvPolynomial α R) :
    aeval Q (aeval P f) = aeval (fun i => aeval Q (P i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X f i hf => rw [map_mul,map_mul,hf,aeval_X,map_mul,aeval_X]

lemma Bound.rename {w' : β → ℤ} (hf : Bound w d f) (φ : α → β)
    (hφ : ∀ i, w' (φ i) ≤ w i) : Bound w' d (MvPolynomial.rename φ f) := by
  have he : MvPolynomial.rename φ f = aeval (fun i => X (φ i) : α → MvPolynomial β R) f := by
    clear hf
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hq hp => rw [map_add,map_add,hq,hp]
    | mul_X p i hp => rw [map_mul,map_mul,hp,rename_X,aeval_X]
  rw [he]
  exact hf.substitute (fun i => (Bound.var _ _).mono (hφ i))
end
end SignedWeights
