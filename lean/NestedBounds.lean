import SignedWeights

/- Simultaneous weights on coefficients and ordinary variables. -/
set_option autoImplicit false
set_option maxHeartbeats 530000
namespace NestedBounds
noncomputable section
open Classical Finset MvPolynomial SignedWeights
open Finsupp (weight)

variable {α β R ι : Type} [CommRing R]

abbrev Nest (β α R : Type) [CommRing R] := MvPolynomial β (MvPolynomial α R)
def Budget (w : β → ℤ) (v : α → ℤ) (d : ℤ) (P : Nest β α R) :=
  ∀ i : β →₀ ℕ, Bound v (d - weight w i) (P.coeff i)

variable {w : β → ℤ} {v : α → ℤ} {d e : ℤ} {P Q : Nest β α R} {a : MvPolynomial α R}

lemma Budget.mono (h : Budget w v d P) (he : d ≤ e) : Budget w v e P :=
  fun i => (h i).mono (by omega)

lemma Budget.zero (w : β → ℤ) (v : α → ℤ) (d : ℤ) :
    Budget w v d (0 : Nest β α R) := by
  intro i
  simpa only [AddMonoidAlgebra.coeff_zero,Finsupp.coe_zero,Pi.zero_apply] using
    (Bound.zero (R := R) v (d - weight w i))

lemma Budget.coefficient (w : β → ℤ) (h : Bound v d a) : Budget w v d (C a) := by
  intro i
  rw [coeff_C]
  split
  · rename_i hi
    simpa [← hi] using h
  exact Bound.zero _ _

lemma Budget.variable (w : β → ℤ) (v : α → ℤ) (i : β) :
    Budget w v (w i) (X i : Nest β α R) := by
  intro j
  rw [coeff_X]
  split
  · rename_i h
    rw [← h,Finsupp.weight_single,one_smul,sub_self]
    exact Bound.one _
  exact Bound.zero _ _

lemma Budget.one (w : β → ℤ) (v : α → ℤ) : Budget w v 0 (1 : Nest β α R) := by
  simpa using Budget.coefficient w (Bound.one (R := R) v)

lemma Budget.add (h : Budget w v d P) (k : Budget w v d Q) : Budget w v d (P+Q) := by
  intro i
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact (h i).add (k i)

lemma Budget.sub (h : Budget w v d P) (k : Budget w v d Q) : Budget w v d (P-Q) := by
  intro i
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  exact (h i).sub (k i)

lemma Budget.mul (h : Budget w v d P) (k : Budget w v e Q) : Budget w v (d+e) (P*Q) := by
  intro i
  rw [coeff_mul]
  apply Bound.sum
  rintro ⟨x,y⟩ hx
  have he : x+y = i := HasAntidiagonal.mem_antidiagonal.mp hx
  rw [← he,map_add]
  exact ((h x).mul (k y)).mono (by omega)

lemma Budget.pow (h : Budget w v d P) (n : ℕ) : Budget w v (n*d) (P^n) := by
  induction n with
  | zero => simpa using (Budget.one (R := R) w v)
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul h

lemma Budget.sum {s : Finset ι} {f : ι → Nest β α R} (h : ∀ i ∈ s, Budget w v d (f i)) :
    Budget w v d (∑ i ∈ s, f i) := by
  intro i
  rw [coeff_sum]
  exact Bound.sum fun j hj => h j hj i

lemma Budget.prod {s : Finset ι} {f : ι → Nest β α R} {b : ι → ℤ}
    (h : ∀ i ∈ s, Budget w v (b i) (f i)) :
    Budget w v (∑ i ∈ s,b i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact Budget.one _ _
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma const_weight (r : ℤ) (x : β →₀ ℕ) :
    weight (fun _ => r) x = r * x.degree := by
  rw [Finsupp.weight_apply,Finsupp.sum,Finsupp.degree_apply,Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [nsmul_eq_mul,mul_comm]

lemma Budget.coeff (h : Budget (fun _ => 0) v d P) (i : β →₀ ℕ) : Bound v d (P.coeff i) := by
  simpa only [const_weight,zero_mul,sub_zero] using h i
end
end NestedBounds
