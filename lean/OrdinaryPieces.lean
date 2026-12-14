import TwoTranslations

/- Track the powers of a common ordinary factor and the order along
the diagonal. The additive decomposition is finite by construction. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
namespace OrdinaryPieces
noncomputable section
open Classical Finset MvPolynomial SignedWeights NestedBounds
open PivotEnergy JetBounds IntegralExpressions TwoTranslations

variable {α K : Type} [Field K] {p s n a b d e r t E J : ℕ} [Fact p.Prime]

inductive Pieces (p : ℕ) [Fact p.Prime] (H : Pair α s K)
    (a d r : ℕ) : Pair α s K → Prop
  | pure (j c : ℕ) (F : Pair α s K) (hr : r ≤ j+c)
      (hz : Zdeg p (a+j*p^s) F) (ht : F.totalDegree+c*H.totalDegree ≤ d)
      (hn : ∀ x, Near p x (j*p^s) F) : Pieces p H a d r (H^c * F)
  | add {F G : Pair α s K} : Pieces p H a d r F → Pieces p H a d r G → Pieces p H a d r (F+G)

variable {F G H : Pair α s K}

lemma Pieces.mono (h : Pieces p H a d r F) (ha : a ≤ b) (hd : d ≤ e) (hr : t ≤ r) :
    Pieces p H b e t F := by
  induction h with
  | pure j c F h h1 h2 h3 =>
    exact pure j c F (hr.trans h) (h1.mono (by omega)) (h2.trans hd) h3
  | add _ _ h k => exact h.add k

lemma Pieces.mul (h : Pieces p H a d r F) (k : Pieces p H b e t G) :
    Pieces p H (a+b) (d+e) (r+t) (F*G) := by
  induction h with
  | add _ _ h₁ h₂ => rw [add_mul]; exact h₁.add h₂
  | pure j c F hr hz ht hn =>
    induction k with
    | add _ _ h₁ h₂ => rw [mul_add]; exact h₁.add h₂
    | pure i m G hs hy hd hk =>
      rw [show H^c*F*(H^m*G) = H^(c+m)*(F*G) by rw [pow_add]; ring]
      refine Pieces.pure (j+i) (c+m) _ (by omega) ((hz.mul hy).mono ?_) ?_ ?_
      · rw [add_mul]; omega
      · rw [add_mul]
        have h0 := totalDegree_mul F G
        omega
      intro x
      rw [add_mul]
      exact (hn x).mul (hk x)

lemma direct (h : r ≤ n) (hz : Zdeg p (a+n*p^s) F) (hd : F.totalDegree ≤ d)
    (hn : ∀ x, Near p x (n*p^s) F) : Pieces p H a d r F := by
  simpa only [pow_zero,one_mul] using (Pieces.pure (p := p) (H := H) (a := a) (d := d)
    (r := r) n 0 F (by omega) hz (by simpa using hd) hn)

lemma static (hz : Zdeg p a F) (hd : F.totalDegree ≤ d) : Pieces p H a d 0 F := by
  apply direct (n := 0) le_rfl (by simpa using hz) hd
  simpa using fun x => Near.all p x F

lemma Pieces.zero : Pieces p H a d r 0 :=
  direct (n := r) le_rfl Zdeg.zero (by simp) fun x => Near.zero _ _ _

lemma Pieces.one : Pieces p H 0 0 0 1 := static Zdeg.one (by simp)

lemma Pieces.pow (h : Pieces p H a d r F) (m : ℕ) :
    Pieces p H (m*a) (m*d) (m*r) (F^m) := by
  induction m with
  | zero => simpa using (Pieces.one (p := p) (H := H))
  | succ m ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul,Nat.succ_mul]
    exact ih.mul h

lemma Pieces.sum {ι : Type} {u : Finset ι} {v : ι → Pair α s K}
    (h : ∀ i ∈ u, Pieces p H a d r (v i)) : Pieces p H a d r (∑ i ∈ u, v i) := by
  induction u using Finset.induction_on with
  | empty => rw [sum_empty]; exact Pieces.zero
  | @insert i u hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Pieces.prod {ι : Type} {u : Finset ι} {v : ι → Pair α s K} {d : ι → ℕ}
    (h : ∀ i ∈ u, Pieces p H 0 (d i) 0 (v i)) :
    Pieces p H 0 (∑ i ∈ u, d i) 0 (∏ i ∈ u, v i) := by
  induction u using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact Pieces.one
  | @insert i u hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma Pieces.extract (h : Pieces p H a d (E+J) F) (hH : Zdeg p 0 H) :
    ∃ B : Pair α s K, Zdeg p (a+J*p^s) B ∧ B.totalDegree ≤ d ∧
      ∀ x, Near p x (J*p^s+1) (F-H^E*B) := by
  induction h with
  | add _ _ h k =>
    obtain ⟨B,hB,hd,hb⟩ := h
    obtain ⟨A,hA,he,ha⟩ := k
    refine ⟨B+A,hB.add hA,(totalDegree_add ..).trans (max_le hd he),fun x => ?_⟩
    rw [mul_add,add_sub_add_comm]
    exact (hb x).add (ha x)
  | pure j c F hr hz ht hn =>
    by_cases hj : j ≤ J
    · refine ⟨H^(c-E)*F,((hH.pow _).mul hz).mono ?_,(totalDegree_mul ..).trans ?_,?_⟩
      · rw [mul_zero,zero_add]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
      · have := totalDegree_pow H (c-E)
        have := Nat.mul_le_mul_right H.totalDegree (Nat.sub_le c E)
        omega
      intro x
      rw [← mul_assoc,← pow_add,Nat.add_sub_cancel' (show E ≤ c by omega),sub_self]
      exact Near.zero _ _ _
    refine ⟨0,Zdeg.zero,by simp,?_⟩
    intro x
    rw [mul_zero,sub_zero]
    have hp := pow_pos (Fact.out : Nat.Prime p).pos s
    exact ((Near.all p x _).mul (hn x)).mono (by
      rw [zero_add]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hp)

lemma Pieces.base (h : H.totalDegree ≤ d) : Pieces p H 0 d 1 H := by
  have hp : Pieces p H 0 d 1 (H^1 * 1) := by
    apply Pieces.pure 0 1 _
    · decide
    · simpa using (Zdeg.one (p := p) (α := α) (s := s) (K := K))
    · simpa using h
    · intro x
      rw [zero_mul]
      exact Near.all _ _ _
  simpa using hp

variable [CharP K p]
lemma gap_piece (i : α) : Pieces p H 0 1 1 (gap p s i) := by
  refine direct (n := 1) le_rfl ?_ (gap_t i) ?_
  · rw [one_mul,zero_add]
    exact gap_deg _
  intro x
  rw [one_mul]
  exact gap_near x i

lemma power_piece (i : α) : Pieces p H 0 1 0 (C (powerVar p s i)) := by
  have h : Pieces p H 0 1 0 (X i) := static (by
    rw [Zdeg,Nat.cast_zero]
    exact Budget.variable _ _ _) (totalDegree_X _).le
  simpa only [gap,sub_add_cancel] using
    ((gap_piece (H := H) (p := p) i).mono le_rfl le_rfl (Nat.zero_le _)).add h
end
end OrdinaryPieces
