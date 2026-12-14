import ExponentDigits

/- Multiplying a cap and range by a power of p. The split
embedding is used only during the division of exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 1290000
namespace Dilation
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction ExponentOperators ExponentDigits
open Sum

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] {p q d D : ℕ}

def form (A : I → J → K) (j : J) : MvPolynomial I K := ∑ i, A i j • X i

abbrev Line (A : I → J → K) (d q : ℕ) :=
  Retract (ones I) (ones J) (form A) d (fun _ => q)

def base (A : I → J → K) : MvPolynomial (I ⊕ J) K →ₐ[K] MvPolynomial I K :=
  aeval (Sum.elim X (form A))

def place (A B : I → J → K) (i : I) : MvPolynomial (I ⊕ J) K :=
  X (inl i) + ∑ j, B i j • (X (inr j) - rename inl (form A j))

def put (A B : I → J → K) : MvPolynomial I K →ₐ[K] MvPolynomial (I ⊕ J) K :=
  aeval (place A B)

def Split (A B : I → J → K) :=
  ∀ j k, ∑ i, A i j * B i k = if k = j then 1 else 0

def Fixed (A : I → J → K) (t : ℕ) := ∀ i j, A i j ^ t = A i j

variable {A B : I → J → K}

omit [Fintype J] in
lemma base_left (A : I → J → K) (f : MvPolynomial I K) :
    base A (rename inl f) = f := by
  have he : (base A).comp (rename inl) = AlgHom.id K _ := by ext i; simp [base]
  exact DFunLike.congr_fun he _

omit [Fintype J] in
lemma base_right (A : I → J → K) (j : J) :
    base A (X (inr j)) = form A j := by simp [base]

lemma undo (A B : I → J → K) (f : MvPolynomial I K) :
    base A (put A B f) = f := by
  have he : (base A).comp (put A B) = AlgHom.id K _ := by
    ext i
    rw [AlgHom.comp_apply,put,aeval_X,place,map_add,map_sum]
    simp only [map_smul,map_sub,base_right,base_left,sub_self,smul_zero,sum_const_zero,add_zero]
    simp [base]
  exact DFunLike.congr_fun he _

lemma puts (h : Split A B) (j : J) :
    put A B (form A j) = X (inr j) := by
  simp only [form,put,map_sum,map_smul,aeval_X,place,smul_add,sum_add_distrib,
    Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp [← Finset.sum_smul,h j,ite_smul]

omit [Fintype J] in
lemma form_weight (A : I → J → K) (j : J) (w : ℕ) :
    Layer (fun _ => w) w (form A j) :=
  sum_at (fun i _ => smul_at (variable_at K (fun _ => w) i) _)

omit [Fintype J] in
lemma base_weight (A : I → J → K) {f : MvPolynomial (I ⊕ J) K}
    (hf : Layer (ones (I ⊕ J)) d f) :
    Layer (ones I) d (base A f) := by
  apply subst_at hf
  rintro (i|j)
  · exact variable_at K (ones I) i
  exact form_weight A j 1

lemma put_weight (A B : I → J → K) {f : MvPolynomial I K}
    (hf : Layer (ones I) d f) :
    Layer (ones (I ⊕ J)) d (put A B f) := by
  apply subst_at hf
  intro i
  apply add_at (variable_at K _ (inl i))
  apply sum_at
  intro j _
  apply smul_at
  apply sub_at (variable_at K _ (inr j))
  rw [form,map_sum]
  apply sum_at
  intro i _
  rw [map_smul,rename_X]
  exact smul_at (variable_at K _ _) _

lemma place_fixed [Fact p.Prime] [CharP K p] (k : ℕ)
    (ha : Fixed A (p^k)) (hb : Fixed B (p^k)) (i : I) :
    put A B (X i) ^ (p^k) = expand (p^k) (put A B (X i)) := by
  rw [put,aeval_X]
  unfold Fixed at ha hb
  have he : MvPolynomial.map (iterateFrobenius K p k) (place A B i) = place A B i := by
    simp only [place,form,map_add,map_sum,rename_X,rename_C,smul_eq_C_mul,map_mul,
      map_sub,map_X,map_C,iterateFrobenius_def,ha,hb]
  rw [← map_iterateFrobenius_expand,map_expand,he]

theorem dilate [Fact p.Prime] [CharP K p] (k : ℕ)
    (ha : Fixed A (p^k)) (hb : Fixed B (p^k)) (h : Split A B)
    (R : Line A d q) (hd : D/(p^k) ≤ d) :
    Nonempty (Line A D (q*p^k)) := by
  let u : I ⊕ J → MvPolynomial J K := Sum.elim (fun _ => 0) X
  let F := R.L.comp (base A).toLinearMap
  let T := ExponentDigits.join u F (p^k)
  have ht := pow_pos (Fact.out : Nat.Prime p).pos k
  refine ⟨⟨T.comp (put A B).toLinearMap,?_,?_,?_,?_⟩⟩
  · change T (put A B 1) = 1
    rw [map_one]
    apply ExponentDigits.unit
    change R.L (base A 1) = 1
    rw [map_one,R.unit]
  · intro n f hf
    apply ExponentDigits.grade u F _ _ _ (put_weight A B hf)
    · rintro (i|j)
      · exact GradedRetraction.empty K (ones J) 1
      exact variable_at K (ones J) j
    exact fun hg => R.grade (base_weight A hg)
  · intro j n f hf hn
    change T (put A B (form A j * f)) = X j * T (put A B f)
    rw [map_mul,puts h]
    apply extend_layer (put_weight A B hf)
    intro x hx
    apply ExponentDigits.carry (D:=d) (i:=inr j) u F ht j rfl
    · intro e g hg he
      change R.L (base A (X (inr j) * g)) = X j * R.L (base A g)
      rw [map_mul,base_right]
      exact R.act j (base_weight A hg) (by unfold ones; omega)
    rw [hx]
    refine (Nat.div_le_div_right ?_).trans hd
    unfold ones at hn
    omega
  intro i f
  change T (put A B (X i ^ (q*p^k) * f)) = 0
  rw [map_mul,map_pow,pow_mul',place_fixed k ha hb,← map_pow,← map_pow]
  apply ExponentDigits.kill u F ht
  intro g
  change R.L (base A (put A B (X i^q)*g)) = 0
  rw [map_mul,undo,R.delete]

end
end Dilation
