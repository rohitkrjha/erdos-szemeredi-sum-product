import Mathlib

/- Calculus for bounded-degree polynomial tests over the rational numbers. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace DegreeCalculus
noncomputable section
open Classical Finset MvPolynomial

variable {ι κ μ : Type} {B D : ℕ}
variable {K : Type} [Field K] {p q : MvPolynomial ι K}

theorem by_degree {P : MvPolynomial ι K → ℕ → Prop}
    (atoms : ∀ c d, P (C c) d)
    (add : ∀ f g d, P f d → P g d → P (f+g) d)
    (step : ∀ f i d, f.totalDegree ≤ d → P f d → P (f*X i) (d+1))
    (hp : p.totalDegree ≤ B) : P p B := by
  have mono : ∀ (u : ι →₀ ℕ) (a : K), ∀ d, (monomial u a).totalDegree ≤ d →
      P (monomial u a) d := by
    apply induction_on_monomial (motive := fun f => ∀ d, f.totalDegree ≤ d → P f d)
    · exact fun a d _ => atoms a d
    intro q i ih t hq
    by_cases hz : q = 0
    · rw [hz,zero_mul]
      simpa only [map_zero] using atoms 0 t
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X] at hq
    cases t with
    | zero => omega
    | succ t => exact step _ _ _ (by omega) (ih _ (by omega))
  rw [← support_sum_monomial_coeff p]
  suffices h : ∀ s ⊆ p.support, P (∑ v ∈ s, monomial v (p.coeff v)) B from h _ Subset.rfl
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simpa using atoms 0 B
  | @insert a s ha ih =>
    intro hs
    rw [sum_insert ha]
    obtain ⟨ha',hs'⟩ := insert_subset_iff.mp hs
    exact add _ _ _ (mono _ _ _ (by
      rw [totalDegree_monomial _ (mem_support_iff.mp ha')]
      exact (le_totalDegree ha').trans hp)) (ih hs')

lemma subst_degree {f : ι → MvPolynomial κ K} (hf : ∀ i, (f i).totalDegree ≤ D)
    (hp : p.totalDegree ≤ B) : (aeval f p).totalDegree ≤ B * D := by
  refine by_degree (P := fun q d => (aeval f q).totalDegree ≤ d*D) ?_ ?_ ?_ hp
  · intro a d
    rw [aeval_C,algebraMap_eq,totalDegree_C]
    exact Nat.zero_le _
  · intro p q d h1 h2
    rw [map_add]
    exact (totalDegree_add ..).trans (max_le h1 h2)
  intro q i d _ ih
  rw [map_mul,aeval_X,add_mul,one_mul]
  exact (totalDegree_mul ..).trans (Nat.add_le_add ih (hf i))

lemma evaluate {f : ι → MvPolynomial κ K} (u : κ → K) (p : MvPolynomial ι K) :
    eval u (aeval f p) = eval (fun i => eval u (f i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,aeval_X,eval_X]

lemma partial_degree (i : ι) (hp : p.totalDegree ≤ B) :
    (pderiv i p).totalDegree ≤ B-1 := by
  refine by_degree (P := fun q d => (pderiv i q).totalDegree ≤ d-1) ?_ ?_ ?_ hp
  · intro a d
    simp
  · intro p q d h1 h2
    rw [map_add]
    exact (totalDegree_add ..).trans (max_le h1 h2)
  intro q j d hq ih
  rw [pderiv_mul,Nat.add_sub_cancel]
  apply (totalDegree_add ..).trans
  apply max_le
  · by_cases hd : d = 0
    · have hz := totalDegree_eq_zero_iff_eq_C.mp (by omega : q.totalDegree = 0)
      rw [hz]
      simp
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X]
    omega
  · by_cases e : j = i
    · rw [e,pderiv_X_self,mul_one]
      exact hq
    rw [pderiv_X,Pi.single_eq_of_ne e,mul_zero,totalDegree_zero]
    exact Nat.zero_le _

lemma constant [CharZero K] (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  ext u
  by_cases he : u = 0
  · simp [he]
  rw [coeff_C,ite_eq_right (Ne.symm he)]
  have hx : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact he (Finsupp.ext h)
  obtain ⟨i,hi⟩ := hx
  let a := u - Finsupp.single i 1
  have ht : a + Finsupp.single i 1 = u := Finsupp.sub_add_single_one_cancel hi
  have hd := coeff_pderiv (i := i) p a
  rw [h,ht] at hd
  have hz : ((0 : MvPolynomial ι K).coeff a) = 0 := by simp
  rw [hz] at hd
  have hn : (a i:K) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (a i))
  exact (mul_eq_zero.mp hd.symm).resolve_right hn

lemma elementary (i j : ι) :
    pderiv i (X j : MvPolynomial ι K) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp
  rw [pderiv_X,Pi.single_eq_of_ne (Ne.symm h),ite_eq_right h]

variable [Fintype ι]
def Diff (p : MvPolynomial ι K) (d : ℕ) (x : ι → K) : Prop :=
  ∃ q : ι → MvPolynomial ι K, (∀ i, (q i).totalDegree ≤ d) ∧
    (∀ i, eval x (q i) = eval x (pderiv i p)) ∧
    ∀ y, eval y p - eval x p = ∑ i, eval y (q i) * (y i - x i)

lemma difference (x : ι → K) (hp : p.totalDegree ≤ B) : Diff p B x := by
  apply by_degree (P := fun q d => Diff q d x) _ _ _ hp
  · intro c d
    exact ⟨fun _ => 0,by simp,by simp,by simp⟩
  · intro p q d h1 h2
    obtain ⟨f,hf,hf0,hf1⟩ := h1
    obtain ⟨g,hg,hg0,hg1⟩ := h2
    refine ⟨fun i => f i + g i,fun i => (totalDegree_add ..).trans
      (max_le (hf i) (hg i)),?_,?_⟩
    · intro i
      rw [map_add,hf0,hg0,map_add,map_add]
    intro y
    simp only [map_add,add_mul,sum_add_distrib,← hf1,← hg1]
    ring
  intro p j d hp hh
  obtain ⟨f,hf,hf0,hf1⟩ := hh
  refine ⟨fun i => f i * X j + C (eval x p) * (if i = j then 1 else 0),?_,?_,?_⟩
  · intro i
    apply (totalDegree_add ..).trans
    apply max_le
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (hf i) (totalDegree_X j).le)
    split <;> simp
  · intro i
    rw [pderiv_mul,elementary,map_add,map_add,map_mul,map_mul,map_mul,map_mul,eval_C,hf0]
  intro y
  simp only [map_mul,map_add,eval_X,eval_C,add_mul,sum_add_distrib]
  have he : (∑ i, eval y (f i) * y j * (y i-x i)) =
      (eval y p - eval x p) * y j := by
    rw [hf1 y,sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he,sum_eq_single j]
  · simp
    ring
  · intro i _ hij
    simp [hij]
  · simp

def direction (p : MvPolynomial ι K) (x v : ι → K) :=
  ∑ i, v i * eval x (pderiv i p)

lemma direction_C (a : K) (x v : ι → K) : direction (C a) x v = 0 := by simp [direction]

lemma direction_X (i : ι) (x v : ι → K) : direction (X i) x v = v i := by
  unfold direction
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    rw [elementary,ite_eq_right hj,map_zero,mul_zero]
  · simp

lemma direction_add (p q : MvPolynomial ι K) (x v : ι → K) :
    direction (p+q) x v = direction p x v + direction q x v := by
  simp only [direction,map_add,mul_add,sum_add_distrib]

lemma direction_mul (p q : MvPolynomial ι K) (x v : ι → K) :
    direction (p*q) x v = direction p x v * eval x q + eval x p * direction q x v := by
  unfold direction
  rw [sum_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pderiv_mul,map_add,map_mul,map_mul]
  ring

lemma direction_sum (z : κ → MvPolynomial ι K) (x v : ι → K) (s : Finset κ) :
    direction (∑ j ∈ s, z j) x v = ∑ j ∈ s, direction (z j) x v := by
  induction s using Finset.induction_on with
  | empty => simp [direction]
  | @insert a t ha ih => rw [sum_insert ha,sum_insert ha,direction_add,ih]

lemma unit_expansion (f : (ι → K) →ₗ[K] (κ → K)) (a : ι → K) (j : κ) :
    (∑ i, f (Pi.single i 1) j * a i) = f a j := by
  have he : ∑ i, a i • (Pi.single i 1 : ι → K) = a := by
    ext k
    rw [Finset.sum_apply,sum_eq_single k]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  conv_rhs => rw [← he,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

def affine (T : (ι → K) →ₗ[K] (κ → K)) (a : κ → K) (j : κ) : MvPolynomial ι K :=
  C (a j) + ∑ i, C (T (Pi.single i 1) j) * X i

lemma affine_eval (T : (ι → K) →ₗ[K] (κ → K)) (a : κ → K) (x : ι → K) :
    (fun i => eval x (affine T a i)) = a + T x := by
  ext i
  simp only [affine,map_add,map_sum,map_mul,eval_C,eval_X,unit_expansion,Pi.add_apply]

lemma affine_degree (T : (ι → K) →ₗ[K] (κ → K)) (a : κ → K) (j : κ) :
    (affine T a j).totalDegree ≤ 1 := by
  apply (totalDegree_add ..).trans
  refine max_le (by simp) (totalDegree_finsetSum_le ?_)
  intro i _
  apply (totalDegree_mul ..).trans
  simp

lemma affine_diff (T : (ι → K) →ₗ[K] (κ → K)) (a : κ → K) (x v : ι → K) (j : κ) :
    direction (affine T a j) x v = T v j := by
  simp only [affine,direction_add,direction_C,direction_sum,direction_mul,
    direction_X,eval_C,zero_mul,zero_add,unit_expansion]

variable [Fintype κ]
lemma affine_rule (T : (ι → K) →ₗ[K] (κ → K)) (a : κ → K) (x v : ι → K)
    (p : MvPolynomial κ K) :
    direction (aeval (affine T a) p) x v = direction p (a+T x) (T v) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C,algebraMap_eq,direction_C,direction_C]
  | add f g hf hg => rw [map_add,direction_add,direction_add,hf,hg]
  | mul_X f j hf =>
    rw [map_mul,direction_mul,direction_mul,hf,aeval_X,direction_X,affine_diff,
      evaluate,affine_eval,eval_X]
    exact congrArg (fun z => direction f (a+T x) (T v)*z + eval (a+T x) f * T v j)
      (congrFun (affine_eval T a x) j)

end
end DegreeCalculus
