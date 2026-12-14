import TaylorProbes

/- An elementary expansion bound for translated integral probes, together
with the prime-independent divisibility of their entries. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
namespace ProbeMass
noncomputable section
open Classical Finset MvPolynomial IntegralExpressions TwoTranslations TaylorProbes

variable {α I : Type} {B D : ℝ} {F G : ZPoly α} {x : α → ℤ}

inductive Cost : ZPoly α → ℝ → Prop
  | atom (i : α →₀ ℕ) (c : ℤ) : Cost (monomial i c) |(c:ℝ)|
  | add {F G : ZPoly α} {B D : ℝ} : Cost F B → Cost G D → Cost (F+G) (B+D)
  | relax {F : ZPoly α} {B D : ℝ} : Cost F B → B ≤ D → Cost F D

lemma Cost.nonneg (h : Cost F B) : 0 ≤ B := by
  induction h with
  | atom => exact abs_nonneg _
  | add _ _ hf hg => exact add_nonneg hf hg
  | relax _ h hf => exact hf.trans h

lemma Cost.bound (h : Cost F B) (q : α →₀ ℕ) : |(F.coeff q:ℝ)| ≤ B := by
  induction h with
  | atom i c => rw [coeff_monomial]; split <;> simp
  | add _ _ hf hg => rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Int.cast_add]; exact (abs_add_le ..).trans (add_le_add hf hg)
  | relax _ h hf => exact hf.trans h

lemma Cost.mul (hf : Cost F B) (hg : Cost G D) : Cost (F*G) (B*D) := by
  induction hf with
  | atom i c =>
    induction hg with
    | atom j d =>
      rw [monomial_mul_monomial]
      simpa only [Int.cast_mul,abs_mul] using Cost.atom (i+j) (c*d)
    | add _ _ hi hj => rw [mul_add,mul_add]; exact hi.add hj
    | relax _ h hi => exact hi.relax (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  | add _ _ hi hj => rw [add_mul,add_mul]; exact hi.add hj
  | relax _ h hi => exact hi.relax (mul_le_mul_of_nonneg_right h hg.nonneg)

lemma Cost.one : Cost (1 : ZPoly α) 1 := by simpa using Cost.atom (α := α) 0 1

lemma Cost.pow (hf : Cost F B) (n : ℕ) : Cost (F^n) (B^n) := by
  induction n with
  | zero => simpa using (Cost.one (α := α))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hf

lemma Cost.sum {s : Finset I} {f : I → ZPoly α} {b : I → ℝ}
    (h : ∀ i ∈ s, Cost (f i) (b i)) : Cost (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Cost.atom (α := α) 0 0)
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Cost.prod {s : Finset I} {f : I → ZPoly α} {b : I → ℝ}
    (h : ∀ i ∈ s, Cost (f i) (b i)) : Cost (∏ i ∈ s, f i) (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Cost.one (α := α))
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def Small (x : α → ℤ) (B : ℝ) := ∀ i, |(x i:ℝ)| ≤ B

lemma Cost.variable (h : Small x B) (i : α) :
    Cost (plain x (X i : ZPoly α)) (1+B) := by
  rw [plain_X,Int.cast_id]
  exact (show Cost (X i : ZPoly α) 1 by simpa [X] using Cost.atom (Finsupp.single i 1) 1).add
    ((Cost.atom 0 _).relax (h i))

lemma Cost.basic (h : Small x B) (i : α →₀ ℕ) :
    Cost (plain x (monomial i 1 : ZPoly α)) ((1+B)^i.degree) := by
  rw [monomial_eq,map_one,one_mul,Finsupp.prod,map_prod,Finsupp.degree_apply,← prod_pow_eq_pow_sum]
  simp only [map_pow]
  exact Cost.prod fun j _ => (Cost.variable h j).pow _

lemma at_zero (x : α → ℤ) (G : ZPoly α) : (plain x G).coeff 0 = eval x G := by
  rw [← constantCoeff_eq]
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp [plain_X,hf]

lemma saving (F G : ZPoly α) (q : α →₀ ℕ) (e : ℕ) :
    (G.coeff 0)^(e-q.degree) ∣ (F * G^e).coeff q := by
  induction e generalizing q with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,← mul_assoc,coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨a,b⟩ hab
    have he : a+b = q := HasAntidiagonal.mem_antidiagonal.mp hab
    subst q
    dsimp
    by_cases hb : b = 0
    · subst b
      rw [add_zero]
      refine dvd_trans (pow_dvd_pow _ (show e+1-a.degree ≤ e-a.degree+1 by omega)) ?_
      rw [pow_succ]
      exact mul_dvd_mul (ih a) (dvd_refl _)
    have hpos : 0 < b.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hb)
    rw [map_add]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : e+1-(a.degree+b.degree) ≤ e-a.degree)).trans (ih a)) _

lemma entry_dvd (x : α → ℤ) (G : ZPoly α) (i q : α →₀ ℕ) (e J : ℕ)
    (hq : q.degree ≤ J) :
    (eval x G)^(e-J) ∣ entry x (G^e) i q := by
  rw [entry,map_mul,map_pow,← at_zero]
  exact (pow_dvd_pow _ (Nat.sub_le_sub_left hq e)).trans (saving ..)

lemma entry_bound (h : Small x B) (hb : 0 ≤ B) (H : ZPoly α) (hc : Cost (plain x H) D)
    (i q : α →₀ ℕ) {d : ℕ} (hi : i.degree ≤ d) :
    |(entry x H i q:ℝ)| ≤ (1+B)^d*D := by
  rw [entry,map_mul]
  exact (((Cost.basic h i).mul hc).bound q).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 1+B) hi) hc.nonneg)

end
end ProbeMass
