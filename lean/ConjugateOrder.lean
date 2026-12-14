import GroupGrading

/- Conjugation by a polynomial point preserves the order of
increments when the variable weights are nonpositive. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ConjugateOrder
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights WittGrading FiniteGrading GroupGrading

variable {ι α K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {w : α → ℤ}
  {g h : GroupAt ι p (Poly α K)}

omit [CharP K p] [DecidableEq ι] in
lemma any_range (hw : ∀ i, w i ≤ 0) (x : RingAt ι p (Poly α K)) : Range w 0 x := by
  rw [precise]
  intro j
  rw [zero_mul]
  exact Bound.by_var _ hw

lemma difference {x : ι → RingAt ι p (Poly α K)} (hx : ∀ i, Range w (-1) (x i))
    (hw : ∀ i, w i ≤ 0) (z : Coef ι (RingAt ι p (Poly α K))) (I : Finset ι) :
    Range w (-1) (push x z I - z I) := by
  unfold push
  rw [← sum_erase_add _ _ (show I ∈ I.powerset from mem_powerset.mpr (Subset.refl _)),
    show I \ I = ∅ by simp,prod_empty,mul_one,add_sub_cancel_right]
  apply Range.sum
  intro J hJ
  have ht := Range.prod (s:=I \ J) (A:=fun _ => (-1:ℤ)) (f:=x) (fun i _ => hx i)
  rw [sum_const,nsmul_eq_mul] at ht
  have hv : 0 < (I \ J).card := by
    obtain ⟨he,hp⟩ := mem_erase.mp hJ
    exact Finset.card_pos.mpr (sdiff_nonempty.mpr fun h' => he (Subset.antisymm
      (mem_powerset.mp hp) h'))
  exact ((any_range hw (z J)).mul ht).mono (by rw [mul_neg_one]; omega)

omit [CharP K p] in
lemma formula (g h : GroupAt ι p (Poly α K)) :
    (g*h*g⁻¹).z = push g.x h.z - (push h.x g.z - g.z) := by
  simp only [mul_z,mul_x,inv_z,push_neg,← push_add]
  rw [show g.x + h.x + -g.x = h.x by abel]
  abel

lemma conjugate (g : GroupAt ι p (Poly α K)) (hh : Wide w (-1) 0 h) (hw : ∀ i, w i ≤ 0) :
    Wide w (-1) 0 (g*h*g⁻¹) := by
  constructor
  · intro i
    rw [mul_x,mul_x,inv_x,show g.x + h.x + -g.x = h.x by abel]
    exact hh.shift i
  intro I
  rw [formula,Pi.sub_apply]
  apply (on_push (fun i => any_range hw (g.x i)) hh.coeff I).sub
  rw [mul_zero,add_zero]
  exact difference hh.shift hw g.z I

lemma bent {u : Poly α K} (hu : Bound w (-1) u) (hh : Wide w (-1) 0 h)
    (hw : ∀ i, w i ≤ 0) (e : Option ι) (t : ℤ) :
    Wide w (-1) 0 (bend h e t u) :=
  (step e (Range.base _ _ hu) 0).mul (conjugate _ hh hw) (by decide)

lemma order_estimate (hh : Wide w (-1) 0 h) (j : Slot ι) :
    Bound w (-ord p j) (project h j) := by
  have he := hh.normal (by decide) j
  cases j <;> simpa only [ord,GroupGrading.measure,Sum.elim_inl,Sum.elim_inr,mul_zero,add_zero,
    one_mul,neg_mul] using he

end
end ConjugateOrder
