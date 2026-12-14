import FrameVectors

/- Clearing denominators leaves a freely scalable row for polynomial tests. -/
set_option autoImplicit false
set_option maxHeartbeats 790000

namespace ScaledRows
noncomputable section
open Classical Finset MvPolynomial DegreeCalculus PolynomialSamples FrameVectors
open SmallBasis IntegerRows

variable {F ι κ : Type} [Field F] [NumberField F]
variable {m d n M D B : ℕ} {A W θ : ℝ} {E : Finset F}
variable {b : Option (Fin m) → F}
variable {p : MvPolynomial ι ℚ}

def restrictLine (x : Vec ι) (p : MvPolynomial ι ℚ) : Polynomial ℚ :=
  aeval (fun i => Polynomial.C (x i) * Polynomial.X) p

lemma line_degree (x : Vec ι) (hp : p.totalDegree ≤ B) :
    (restrictLine x p).natDegree ≤ B := by
  unfold restrictLine
  refine by_degree (P := fun q d =>
    (aeval (fun i => Polynomial.C (x i) * Polynomial.X) q : Polynomial ℚ).natDegree ≤ d) ?_ ?_ ?_ hp
  · intro a d
    simp [Polynomial.algebraMap_eq]
  · intro p q d h₁ h₂
    rw [map_add]
    exact Polynomial.natDegree_add_le .. |>.trans (max_le h₁ h₂)
  intro p i d _ ih
  rw [map_mul,aeval_X]
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih
    (Polynomial.natDegree_mul_le.trans (by simp)))

lemma line_apply (x : Vec ι) (t : ℚ) (p : MvPolynomial ι ℚ) :
    (restrictLine x p).eval t = eval (t • x) p := by
  unfold restrictLine
  induction p using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_eq]
  | add p q h₁ h₂ => rw [map_add,Polynomial.eval_add,h₁,h₂,map_add]
  | mul_X p i ih =>
    rw [map_mul,aeval_X,Polynomial.eval_mul,ih,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,map_mul,eval_X,Pi.smul_apply,smul_eq_mul,mul_comm (x i)]

def Tests (S : (ι → ℤ) → Prop) (B : ℕ) :=
  ∀ p : MvPolynomial ι ℚ, p.totalDegree ≤ B →
    (∀ a, S a → eval (fun i => (a i:ℚ)) p = 0) → p = 0

def prepend {α : Type} (t : α) (x : ι → α) (i : Option ι) : α := i.elim t x

def ray (v : Vec ι) := prepend 1 v

lemma chart {p : MvPolynomial (Option ι) ℚ}
    (hz : ∀ v : Vec ι, ∀ t : ℚ, eval (t • ray v) p = 0) : p = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.univ \ ({0} : Set ℚ))
    (fun _ => Set.infinite_univ.sdiff (Set.finite_singleton _))
  intro x hx
  have hx' : x none ≠ 0 := (hx none (Set.mem_univ _)).2
  have he : (x none) • ray (fun i => x (some i) / x none) = x := by
    funext i
    cases i with
    | none => exact mul_one _
    | some i => exact mul_div_cancel₀ _ hx'
  rw [map_zero,← he]
  exact hz _ _

def scaledVars (t : ℚ) : Option ι → MvPolynomial ι ℚ :=
  prepend (C t) (fun i => C t * X i)

lemma scaled_degree (t : ℚ) (i : Option ι) :
    (scaledVars (ι := ι) t i).totalDegree ≤ 1 := by
  cases i with
  | none => exact (totalDegree_C _).trans_le (Nat.zero_le _)
  | some i => exact (totalDegree_mul (C t) (X i)).trans (by simp)

lemma scaled_eval (t : ℚ) (v : Vec ι) (p : MvPolynomial (Option ι) ℚ) :
    eval v (aeval (scaledVars t) p) = eval (t • ray v) p := by
  rw [evaluate]
  apply congrArg (fun a => eval a p)
  funext i
  cases i with
  | none => exact (eval_C ..).trans (mul_one _).symm
  | some i => change eval v (C t * X i) = t * v i; rw [map_mul,eval_C,eval_X]

def bounded (b : Option (Fin m) → F) (E : Finset F) (D : ℕ) (H : ℝ) (a : Row m) :=
  Realizes b E D a ∧ ∀ j, |(a j:ℝ)| ≤ Real.exp H

lemma bound_mult {i : Fin (B+1)} {x : ℤ} (hw : (B:ℝ) ≤ W)
    (hx : |(x:ℝ)| ≤ Real.exp (A*W)) :
    |((((i.val+1:ℕ):ℤ)*x:ℤ):ℝ)| ≤ Real.exp ((A+1)*W) := by
  rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),add_mul,one_mul,
    Real.exp_add,mul_comm]
  apply mul_le_mul hx _ (Nat.cast_nonneg _) (Real.exp_pos _).le
  rw [Nat.cast_add,Nat.cast_one]
  exact (add_le_add_left ((Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans hw) _).trans
    (Real.add_one_le_exp W)

lemma all_multiples (h : RowFamily E d m n M A W θ b D)
    (hw : (B:ℝ) ≤ W) {z : Option (Fin m) → F} (hz : ∀ i, z i ∈ E) :
    ∃ q : ℤ, q ≠ 0 ∧ ∀ i : Fin (B+1),
      ∃ a : Row m, bounded b E D ((A+1)*W) a ∧
        (fun j => (a j:ℚ)) = (((i.val+1:ℕ):ℚ)*q) • ray (coords b (value b D z)) := by
  obtain ⟨a,q,ha⟩ := h.solve z hz
  obtain ⟨H,hb⟩ := h.frame
  have he := solve_coords hb ha
  refine ⟨q,ha.1,?_⟩
  intro i
  let k := i.val+1
  let r : Row m := prepend (k*q) (fun j => k*a j)
  refine ⟨r,⟨⟨z,hz,mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) ha.1,?_⟩,?_⟩,?_⟩
  · change ∑ j, ((k*a j:ℤ):F)*b j = ((k*q:ℤ):F)*value b D z
    simp only [Int.cast_mul,mul_assoc,← mul_sum,ha.2.1]
  · intro j
    cases j with
    | none => exact bound_mult (i := i) hw ha.2.2.2
    | some j => exact bound_mult (i := i) hw (ha.2.2.1 j)
  funext j
  cases j with
  | none =>
    change ((k*q:ℤ):ℚ) = (k:ℚ)*q*1
    simp
  | some j =>
    change ((k*a j:ℤ):ℚ) = (k:ℚ)*q*coords b (value b D z) j
    rw [Int.cast_mul,Int.cast_natCast,mul_assoc]
    exact congrArg ((k:ℚ)*·) (congrFun he j)

lemma row_tests (h : RowFamily E d m n M A W θ b D)
    (hw : (B:ℝ) ≤ W) (ht : FieldTests b D E B) :
    Tests (bounded b E D ((A+1)*W)) B := by
  intro p hp hz
  apply chart
  intro v t
  have he : aeval (scaledVars t) p = 0 := by
    apply ht _ (by simpa using subst_degree (scaled_degree t) hp)
    intro z hz'
    rw [scaled_eval]
    let x := ray (coords b (value b D z))
    obtain ⟨q,hq,h⟩ := all_multiples h hw hz'
    let f : Fin (B+1) → ℚ := fun i => ((i.val+1:ℕ):ℚ)*q
    have hf : Function.Injective f := by
      intro i j hij
      have hh := mul_right_cancel₀ (Int.cast_ne_zero.mpr hq : (q:ℚ) ≠ 0) hij
      exact Fin.ext (Nat.succ.inj (Nat.cast_injective (R := ℚ) hh))
    have hm (i : Fin (B+1)) : (restrictLine x p).eval (f i) = 0 := by
      obtain ⟨a,ha,he⟩ := h i
      rw [line_apply]
      change eval (f i • x) p = 0
      exact (congrArg (fun y => eval y p) he.symm).trans (hz a ha)
    have hz₀ := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (restrictLine x p) hf hm
      (by rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (line_degree x hp))
    rw [← line_apply,hz₀,Polynomial.eval_zero]
  rw [← scaled_eval,he,map_zero]

def product {I : Type} (S : (ι → ℤ) → Prop) (a : (I × ι) → ℤ) :=
  ∀ i, S (fun j => a (i,j))

lemma power {I : Type} [Fintype I] {S : (ι → ℤ) → Prop} (h : Tests S B) :
    Tests (product (I := I) S) B := by
  intro p hp hz
  have hh (s : Finset I) (x : I × ι → ℚ)
      (hx : ∀ i ∉ s, ∃ a : ι → ℤ, S a ∧ ∀ j, x (i,j) = a j) : eval x p = 0 := by
    induction s using Finset.induction_on generalizing x with
    | empty =>
      choose a ha he using fun i => hx i (notMem_empty _)
      have hm : x = fun ij => (a ij.1 ij.2:ℚ) := funext fun ⟨i,j⟩ => he i j
      rw [hm]
      exact hz (fun ij => a ij.1 ij.2) ha
    | @insert i s hi ih =>
      let f : I × ι → MvPolynomial ι ℚ :=
        fun ij => if ij.1 = i then X ij.2 else C (x ij)
      have hd (ij) : (f ij).totalDegree ≤ 1 := by unfold f; split <;> simp
      have hv : aeval f p = 0 := by
        apply h _ (by simpa using subst_degree hd hp)
        intro a ha
        rw [evaluate]
        apply ih
        intro k hk
        by_cases hki : k = i
        · subst k
          exact ⟨a,ha,by simp [f]⟩
        obtain ⟨b,hb,he⟩ := hx k (by simp [hki,hk])
        exact ⟨b,hb,fun j => by simp [f,hki,he]⟩
      have he : (fun k => eval (fun j => x (i,j)) (f k)) = x := by
        funext ⟨k,j⟩
        by_cases hi' : k = i <;> simp [f,hi']
      rw [← he,← evaluate,hv,map_zero]
  exact MvPolynomial.funext fun x => (hh univ x (by simp)).trans (map_zero _).symm
end
end ScaledRows
