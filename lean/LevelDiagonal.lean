import LevelSplitting

/- At a fixed weight the nonlinear error involves only
earlier variables. Subtracting it before evaluating a linear
retraction converts the triangular system to the linear one. -/
set_option autoImplicit false
set_option maxHeartbeats 1170000
namespace LevelDiagonal
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction ExponentOperators ExponentDigits PivotEnergy LevelSplitting
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Fintype I] [Field K] {p s d D q : ℕ} [Fact p.Prime]
  {A : I → J → K} {E : Slot J s → Scalar I s K}

structure Tri (p : ℕ) (A : I → J → K) (E : Slot J s → Scalar I s K) : Prop where
  pure : ∀ x, Layer (wt p) (wt p x) (E x)
  first : ∀ i j t, (E (j,t)).coeff (Finsupp.single (i,t) 1) = A i j

def gap (A : I → J → K) (E : Slot J s → Scalar I s K) (h : Fin (s+1)) (j : J) :=
  E (j,h) - line A j h

def corrected (A : I → J → K) (E : Slot J s → Scalar I s K) (h : Fin (s+1)) (j : J) :=
  line A j h - gap A E h j

omit [Fact p.Prime] in
lemma line_weight (A : I → J → K) (p : ℕ) (j : J) (h : Fin (s+1)) :
    Layer (wt p) (p^h.val) (line A j h) :=
  sum_at fun i _ => smul_at (variable_at K (wt p) (i,h)) _

omit [Fact p.Prime] in
lemma correction (hE : Tri p A E) (h : Fin (s+1)) (j : J) :
    Layer (wt p) (p^h.val) (corrected A E h j) :=
  sub_at (line_weight A p j h) (sub_at (hE.pure (j,h)) (line_weight A p j h))

omit [Fintype I] in
lemma isolate {h : Fin (s+1)} {x : Expn I s} {i : I}
    (hx : weight (wt p) x ≤ p^h.val) (hi : x (i,h) ≠ 0) : x = Finsupp.single (i,h) 1 := by
  let y := x - Finsupp.single (i,h) 1
  have he : y + Finsupp.single (i,h) 1 = x :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))
  rw [← he,map_add,Finsupp.weight_single,one_smul,wt] at hx
  change weight (wt p) y + p^h.val ≤ p^h.val at hx
  have hy : y = 0 := DistributionBasis.weight_zero (p:=p) (by omega)
  rw [hy,zero_add] at he
  exact he.symm

omit [Fintype I] in
lemma before (hE : Tri p A E) (j : J) {h t : Fin (s+1)} (ht : t.val < h.val) :
    misses h (E (j,t)) := by
  intro x hx i
  have he : weight (wt p) x < p^h.val :=
    (hE.pure (j,t) x hx).trans_lt (Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt ht)
  by_contra hn
  rw [isolate he.le hn,Finsupp.weight_single,one_smul] at he
  exact (lt_irrefl _) he

lemma independent (hE : Tri p A E) (h : Fin (s+1)) (j : J) : misses h (gap A E h j) := by
  intro x hx i
  have he : weight (wt p) x = p^h.val :=
    sub_at (hE.pure (j,h)) (line_weight A p j h) x hx
  by_contra hn
  rw [isolate he.le hn,gap,line,mem_support_iff] at hx
  apply hx
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hE.first,coeff_sum,
    sum_eq_single_of_mem i (mem_univ _)]
  · simp [coeff_X]
  intro k _ hk
  simp [coeff_X,Finsupp.single_eq_single_iff,hk]

omit [Fintype I] in
lemma misses_power {h t : Fin (s+1)} (ht : t ≠ h) (i : I) (n : ℕ) :
    misses h ((X (i,t) : Scalar I s K)^n) := by
  intro x hx j
  rw [mem_support_iff,coeff_X_pow] at hx
  have he : Finsupp.single (i,t) n = x := Classical.byContradiction fun hn => hx (ite_eq_right hn)
  rw [← he,Finsupp.single_eq_of_ne (by simp [Ne.symm ht])]

lemma misses_form (A : I → J → K) {h t : Fin (s+1)} (ht : t ≠ h) (j : J) :
    misses h (line A j t) := by
  intro x hx i
  rw [line,mem_support_iff,coeff_sum] at hx
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hx
  rw [coeff_smul] at hk
  have hv : x ∈ ((X (k,t) : Scalar I s K)^1).support := by
    rw [pow_one,mem_support_iff]
    exact fun h => hk (by rw [h,smul_zero])
  exact misses_power ht k 1 x hv i

theorem straighten (hE : Tri p A E) (h : Fin (s+1)) (R : Dilation.Line A d q)
    (j : J) {n : ℕ} {f : Scalar I s K} (hf : Layer (wt p) n f)
    (hd : p^h.val+n ≤ D) (hr : D/p^h.val ≤ d) :
    process h (corrected A E h) R (E (j,h) * f) =
      line A j h * process h (corrected A E h) R f := by
  have he : E (j,h) = line A j h + gap A E h j := by unfold gap; abel
  rw [he,add_mul,map_add,linear_all _ _ _ _ _ hf hd hr,
    factor _ _ _ (independent hE h j),← add_mul]
  unfold corrected
  rw [sub_add_cancel]

end
end LevelDiagonal
