import SignedWeights

/- Test divisibility by moving one coordinate over a rational function field. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace VariableOrder
noncomputable section
open Classical Finset MvPolynomial SignedWeights

variable {α K E : Type} [Field K] [Field E] {i : α}
variable (u : MvPolynomial α K →+* E)

def move (i : α) : MvPolynomial α K →+* Polynomial E :=
  eval₂Hom ((Polynomial.C.comp u).comp C) fun j =>
    Polynomial.C (u (X j)) * if j = i then Polynomial.X else 1

lemma move_X (i j : α) :
    move u i (X j) = Polynomial.C (u (X j)) * if j = i then Polynomial.X else 1 := by
  simp [move]

lemma move_C (i : α) (x : K) : move u i (C x) = Polynomial.C (u (C x)) := by
  simp [move]

lemma monomial_move (i : α) (x : α →₀ ℕ) (a : K) :
    move u i (monomial x a) = Polynomial.C (u (monomial x a)) * Polynomial.X ^ x i := by
  rw [monomial_eq]
  simp only [map_mul,move_C,Finsupp.prod,map_prod,map_pow,move_X,mul_pow,prod_mul_distrib]
  have he : (∏ j ∈ x.support, (if j = i then (Polynomial.X : Polynomial E) else 1) ^ x j)
      = Polynomial.X ^ x i := by
    rw [prod_eq_single i]
    · simp
    · intro j _ h
      simp [h]
    intro h
    simp [Finsupp.notMem_support_iff.mp h]
  rw [he,mul_assoc]

def part (i : α) (n : ℕ) (f : MvPolynomial α K) :=
  ∑ x ∈ f.support with x i = n, monomial x (f.coeff x)

lemma part_coeff (i : α) (f : MvPolynomial α K) {x : α →₀ ℕ} (hx : x ∈ f.support) :
    (part i (x i) f).coeff x = f.coeff x := by
  rw [part,coeff_sum,sum_eq_single x]
  · simp
  · intro y _ h
    simp [coeff_monomial,h]
  · simp [hx]

lemma test_coeff (i : α) (f : MvPolynomial α K) (n : ℕ) :
    (move u i f).coeff n = u (part i n f) := by
  conv_lhs => rw [← support_sum_monomial_coeff f,map_sum]
  rw [Polynomial.finsetSum_coeff,part,map_sum,sum_filter]
  apply sum_congr rfl
  intro x _
  rw [monomial_move,Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n = x i
  · simp [hn]
  simp [hn,Ne.symm hn]

theorem test {b : ℕ} {f : MvPolynomial α K} (hu : Function.Injective u)
    (h : Polynomial.X^b ∣ move u i f) : (X i)^b ∣ f := by
  rw [power_dvd_iff]
  intro x hx
  by_contra! hn
  have hh := Polynomial.X_pow_dvd_iff.mp h _ hn
  rw [test_coeff] at hh
  have he := part_coeff i f hx
  rw [hu (hh.trans (map_zero _).symm)] at he
  exact mem_support_iff.mp hx (he.symm.trans (by simp))

theorem under {β : Type} {f : MvPolynomial β K} {g : β → MvPolynomial α K} (i : α) :
    move u i (aeval g f) =
      eval₂Hom (Polynomial.C.comp (u.comp C)) (fun j => move u i (g j)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C,algebraMap_eq,move_C,eval₂Hom_C]; rfl
  | add f h hf hh => rw [map_add,map_add,hf,hh,map_add]
  | mul_X f j hf => rw [map_mul,map_mul,hf,aeval_X,map_mul,eval₂Hom_X']
end
end VariableOrder
