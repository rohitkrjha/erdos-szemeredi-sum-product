import SquareLine

/- Collapsing repeated rows. Every monomial in the q-th power
of the sum of q-1 variables is divisible by a square. -/
set_option autoImplicit false
set_option maxHeartbeats 1110000
namespace RepeatedRows
noncomputable section
open Classical Finset SignSwitch BooleanPotential
  MvPolynomial GradedRetraction EncodedTests ExponentDigits ExponentOperators
  LevelRetractions DistributionDegrees
open Finsupp (weight)

variable {I J K U : Type} [Fintype I] [Fintype J] [Field K] [Fintype U]
  {p d q : ℕ} {A : I → J → ℤ}

def copies (A : I → J → ℤ) (U : Type) := fun x : I × U => A x.1
def combine (U K : Type) [Fintype U] [Field K] (i : I) : MvPolynomial (I × U) K :=
  ∑ u, X (i,u)
def count (i : I) := fun x : I × U => if x.1 = i then (1:ℕ) else 0

lemma amount (i : I) (x : I × U →₀ ℕ) :
    weight (count i) x = ∑ u, x (i,u) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type,
    sum_eq_single_of_mem i (mem_univ _)]
  · simp [count]
  intro a _ ha
  simp [count,ha]

lemma repeats (i : I) {x : I × U →₀ ℕ} (h : Fintype.card U < q)
    (hx : x ∈ (combine U K i ^ q).support) : ∃ j, 2 ≤ x (i,j) := by
  have he : Layer (count i) 1 (combine U K i) := by
    apply sum_at
    intro u _
    simpa [count] using variable_at K (count (U:=U) i) (i,u)
  have hh := pow_at he q x hx
  rw [amount,mul_one] at hh
  by_contra! hn
  have hle := sum_le_sum (s:=univ) (fun j _ => Nat.le_of_lt_succ (hn j))
  rw [hh,sum_const,card_univ,smul_eq_mul,mul_one] at hle
  exact h.not_ge hle

omit [Fintype J] in
lemma kill (R : Dilation.Line (reduce K (copies A U)) d 2)
    (i : I) (h : Fintype.card U < q) (f : MvPolynomial (I × U) K) :
    R.L (combine U K i ^ q * f) = 0 := by
  rw [monomials (combine U K i ^ q),sum_mul,map_sum]
  apply sum_eq_zero
  intro x hx
  obtain ⟨j,hj⟩ := repeats i h hx
  have ha : x - Finsupp.single (i,j) 2 + Finsupp.single (i,j) 2 = x :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hj)
  have he : mon K x = X (i,j)^2 * mon K (x - Finsupp.single (i,j) 2) := by
    conv_lhs => rw [← ha]
    unfold mon
    rw [monomial_add_single,mul_comm]
  rw [smul_mul_assoc,map_smul,he,mul_assoc,R.delete,smul_zero]

omit [Fintype J] in
theorem fold (R : Dilation.Line (reduce K (copies A U)) d 2)
    (h : Fintype.card U < q) : Nonempty (Dilation.Line (reduce K A) d q) := by
  let φ : MvPolynomial I K →ₐ[K] MvPolynomial (I × U) K := aeval (combine U K)
  have hp {f : MvPolynomial I K} {n : ℕ} (hf : Layer (ones I) n f) :
      Layer (ones (I × U)) n (φ f) :=
    subst_at hf fun i => sum_at fun j _ => variable_at K _ (i,j)
  have he (j : J) : φ (Dilation.form (reduce K A) j) =
      Dilation.form (reduce K (copies A U)) j := by
    simp only [φ,Dilation.form,map_sum,map_smul,aeval_X,combine,
      Finset.smul_sum,Fintype.sum_prod_type]
    rfl
  refine ⟨⟨R.L.comp φ.toLinearMap,?_,?_,?_,?_⟩⟩
  · change R.L (φ 1) = 1
    rw [map_one,R.unit]
  · exact fun hf => R.grade (hp hf)
  · intro j n f hf hn
    change R.L (φ (Dilation.form (reduce K A) j * f)) = X j * R.L (φ f)
    rw [map_mul,he]
    exact R.act j (hp hf) hn
  intro i f
  change R.L (φ (X i ^ q * f)) = 0
  unfold φ
  rw [map_mul,map_pow,aeval_X]
  exact kill R i h _

def hurdle (A : I → J → ℤ) (q d : ℕ) :=
  threshold (copies A (Fin (q-1))) d

theorem line [Nonempty I] [CharP K p] (h : Design A)
    (hq : 2 ≤ q) (hd : 200 * d ≤ Fintype.card I * q) (hp : hurdle A q d < p) :
    Nonempty (Dilation.Line (reduce K A) d q) := by
  have h' : Design (copies A (Fin (q-1))) := SignSwitch.copies h _
  let _ : NeZero (q-1) := ⟨by omega⟩
  have hr : 100*d ≤ Fintype.card (I × Fin (q-1)) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    have ht := Nat.mul_le_mul_left (Fintype.card I) (show q ≤ (q-1)*2 from by omega)
    rw [← mul_assoc] at ht
    omega
  obtain ⟨R⟩ := SquareLine.square (K:=K) h' hr hp
  exact fold R (by rw [Fintype.card_fin]; omega)

end
end RepeatedRows
