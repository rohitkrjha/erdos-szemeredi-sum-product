import LevelDiagonal

/- Put the levels together in increasing order, treating
powers of one level at a time. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LevelRetractions
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction ExponentOperators ExponentDigits PivotEnergy LevelSplitting
  LevelDiagonal ProbeConversion
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] {p s d D q : ℕ} [Fact p.Prime]
  {A B : I → J → K} {E : Slot J s → Scalar I s K}

def hybrid (A : I → J → K) (E : Slot J s → Scalar I s K)
    (k : ℕ) (x : Slot J s) := if x.2.val < k then E x else line A x.1 x.2

structure Stage (p : ℕ) (A : I → J → K) (E : Slot J s → Scalar I s K)
    (D q k : ℕ) where
  L : Scalar I s K →ₗ[K] Scalar J s K
  unit : L 1 = 1
  grade : ∀ {n f}, Layer (wt p) n f → Layer (wt p) n (L f)
  step : ∀ x {n f}, Layer (wt p) n f → wt p x + n ≤ D →
    L (hybrid A E k x * f) = X x * L f
  kill : ∀ i : Slot I s, i.2.val < k → ∀ f, L (X i ^ cap p q i * f) = 0

omit [Fact p.Prime] in
lemma initial (p s D q : ℕ) (hb : Dilation.Split A B) (E : Slot J s → Scalar I s K) :
    Nonempty (Stage p A E D q 0) := by
  let y (i : Slot I s) : Scalar J s K := ∑ j, B i.1 j • X (j,i.2)
  let φ : Scalar I s K →ₐ[K] Scalar J s K := aeval y
  have he (x : Slot J s) : φ (line A x.1 x.2) = X x := by
    simp only [line,φ,map_sum,map_smul,aeval_X,y,Finset.smul_sum,smul_smul]
    rw [sum_comm]
    simp [← Finset.sum_smul,hb x.1,ite_smul]
  refine ⟨⟨φ.toLinearMap,φ.map_one,?_,?_,?_⟩⟩
  · intro n f hf
    apply subst_at hf
    intro i
    exact sum_at fun j _ => smul_at (variable_at K (wt p) (j,i.2)) _
  · intro x n f _ _
    change φ (hybrid A E 0 x * f) = X x * φ f
    rw [hybrid,ite_eq_right (Nat.not_lt_zero _),map_mul,he]
  intro i hi
  exact (Nat.not_lt_zero _ hi).elim

omit [Fintype J] in
lemma next_action (hE : Tri p A E) (h : Fin (s+1)) (R : Dilation.Line A (D/p^h.val) d)
    (x : Slot J s) {n : ℕ} {f : Scalar I s K}
    (hf : Layer (wt p) n f) (hd : wt p x+n ≤ D) :
    process h (corrected A E h) R (hybrid A E (h.val+1) x * f) =
      hybrid A E h.val x * process h (corrected A E h) R f := by
  obtain ⟨j,t⟩ := x
  rcases lt_trichotomy t.val h.val with ht|ht|ht
  · simp only [hybrid,ite_eq_left ht,ite_eq_left (Nat.lt_succ_of_lt ht)]
    exact factor h _ R (before hE j ht) f
  · obtain rfl := Fin.ext ht
    simp only [hybrid,ite_eq_left (Nat.lt_succ_self _),ite_eq_right (lt_irrefl _)]
    exact straighten hE t R j hf hd le_rfl
  simp only [hybrid,ite_eq_right (show ¬t.val < h.val + 1 from by omega),ite_eq_right ht.not_gt]
  exact factor h _ R (misses_form A (fun he => ht.ne (congrArg Fin.val he.symm)) j) f

omit [Fintype J] in
lemma advance (hE : Tri p A E) (h : Fin (s+1)) (S : Stage p A E D q h.val)
    (R : Dilation.Line A (D/p^h.val) (q*p^(s-h.val))) :
    Nonempty (Stage p A E D q (h.val+1)) := by
  let P := process h (corrected A E h) R
  refine ⟨⟨S.L.comp P,?_,?_,?_,?_⟩⟩
  · rw [LinearMap.comp_apply]
    exact (congrArg S.L (LevelSplitting.unit h _ R)).trans S.unit
  · exact fun hf => S.grade (grade _ _ R (correction hE h) hf)
  · intro x n f hf hd
    rw [LinearMap.comp_apply]
    unfold P
    rw [next_action hE h R x hf hd]
    exact S.step x (grade _ _ R (correction hE h) hf) hd
  intro i hi f
  rw [LinearMap.comp_apply]
  unfold P
  obtain ⟨i,t⟩ := i
  change t.val < h.val+1 at hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with ht|ht
  · rw [factor _ _ _ (misses_power (Fin.ne_of_val_ne ht.ne) i _)]
    exact S.kill (i,t) ht _
  have he := Fin.ext ht
  subst t
  rw [cap,deleted,map_zero]

theorem build [CharP K p] (hE : Tri p A E) (hb : Dilation.Split A B)
    (ha : ∀ k, Dilation.Fixed A (p^k)) (hb' : ∀ k, Dilation.Fixed B (p^k))
    (R : Dilation.Line A d q) (hd : D / p^s ≤ d) :
    Nonempty (Retract (wt p) (wt p) E D (cap p q)) := by
  have hi (k : ℕ) (hk : k ≤ s+1) : Nonempty (Stage p A E D q k) := by
    induction k with
    | zero => exact initial p s D q hb E
    | succ k ih =>
      obtain ⟨S⟩ := ih (by omega)
      let h : Fin (s+1) := ⟨k,hk⟩
      have hm : D / p^h.val / p^(s-h.val) ≤ d := by
        rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ h.isLt)]
        exact hd
      obtain ⟨T⟩ := Dilation.dilate _ (ha _) (hb' _) hb R hm
      exact advance hE h S T
  obtain ⟨S⟩ := hi (s+1) le_rfl
  refine ⟨⟨S.L,S.unit,S.grade,?_,fun i => S.kill i i.2.isLt⟩⟩
  intro x n f hf hn
  simpa only [hybrid,ite_eq_left x.2.isLt] using S.step x hf hn

def reduce (K : Type) [Field K] (a : I → J → ℤ) := fun i j => (a i j : K)

theorem sufficient [CharP K p] {a : I → J → ℤ} (hb : Dilation.Split (reduce K a) B)
    (hb' : ∀ k, Dilation.Fixed B (p^k))
    (R : Dilation.Line (reduce K a) d q) (hd : D / p^s ≤ d) :
    Systems a K s p q D := by
  intro E hp hf
  refine build ⟨hp,hf⟩ hb ?_ hb' R hd
  intro k i j
  change (a i j:K) ^ (p^k) = (a i j:K)
  rw [← iterateFrobenius_def,map_intCast]

end
end LevelRetractions
