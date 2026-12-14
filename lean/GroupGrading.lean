import ChartMaps
import FiniteGrading

/- With slope one these are upper bounds on degree. With
intercept minus one and zero slope they bound order from below. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace GroupGrading
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights WittGrading FiniteGrading

variable {ι α K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {w : α → ℤ} {a d : ℤ}
  {g h : GroupAt ι p (Poly α K)}

def measure (p : ℕ) (a d : ℤ) : Slot ι → ℤ :=
  Sum.elim (fun _ => a) (fun i => (a+i.1.card*d)*(p:ℤ)^i.2.val)
def deg (p : ℕ) : Slot ι → ℤ := measure p 1 1
def ord (p : ℕ) : Slot ι → ℤ := measure p 1 0

structure Wide (w : α → ℤ) (a d : ℤ) (g : GroupAt ι p (Poly α K)) : Prop where
  shift : ∀ i, FiniteGrading.Range w a (g.x i)
  coeff : ∀ I, FiniteGrading.Range w (a+I.card*d) (g.z I)

lemma on_push {x : ι → RingAt ι p (Poly α K)} {z : Coef ι (RingAt ι p (Poly α K))}
    (hx : ∀ i, Range w d (x i)) (hz : ∀ I : Finset ι, Range w (a+I.card*d) (z I))
    (I : Finset ι) : Range w (a+I.card*d) (push x z I) := by
  apply Range.sum
  intro J hJ
  have ht := Range.prod (s:=I \ J) (A:=fun _ => d) (f:=x) (fun i _ => hx i)
  rw [sum_const,nsmul_eq_mul] at ht
  have he : ((I \ J).card:ℤ) + J.card = I.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (mem_powerset.mp hJ)
  rw [← he,show a + (((I \ J).card:ℤ) + J.card)*d = (a+J.card*d)+(I \ J).card*d by ring]
  exact (hz J).mul ht

lemma Wide.mul (hg : Wide w a d g) (hh : Wide w a d h) (ha : a ≤ d) :
    Wide w a d (g*h) :=
  ⟨fun i => (hg.shift i).add (hh.shift i),fun I =>
    (hg.coeff I).add (on_push (fun i => (hg.shift i).mono ha) hh.coeff I)⟩

lemma Wide.inv (hg : Wide w a d g) (ha : a ≤ d) : Wide w a d g⁻¹ :=
  ⟨fun i => (hg.shift i).neg,fun I =>
    (on_push (fun i => ((hg.shift i).neg).mono ha) hg.coeff I).neg⟩

omit [CharP K p] [DecidableEq ι] in
lemma Wide.low_bound (hg : Wide w a d g) (i : ι) : Range w a (low g i) := by
  apply Range.base
  simpa only [Fin.val_zero,pow_zero,mul_one,head,base_apply] using (hg.shift i).slot 0

lemma Wide.core_bound (hg : Wide w a d g) (ha : a ≤ d) (I : Finset ι) :
    Range w (a+I.card*d) (core g I) :=
  on_push (fun i => ((hg.low_bound i).neg).mono ha) hg.coeff I

lemma Wide.normal (hg : Wide w a d g) (ha : a ≤ d) (i : Slot ι) :
    Bound w (measure p a d i) (project g i) := by
  rcases i with j|⟨I,j⟩
  · simpa only [Fin.val_zero,pow_zero,mul_one,measure,project,Sum.elim_inl,head,base_apply]
      using (hg.shift j).slot 0
  rw [project,Sum.elim_inr,value,shorten,TruncatedWittVector.coeff_truncate]
  exact (hg.core_bound ha I).slot _

lemma chart_bound (ha : a ≤ d) {u : Slot ι → Poly α K}
    (hu : ∀ i, Bound w (measure p a d i) (u i)) : Wide w a d (chart p u) := by
  have ht (i : ι) : Range w a (top p u i) := Range.base _ _ (hu (.inl i))
  refine ⟨ht,on_push (fun i => (ht i).mono ha) ?_⟩
  intro I
  rw [precise]
  intro j
  rw [fill,TruncatedWittVector.coeff_mk]
  split
  · rename_i hj
    exact hu (.inr ⟨I,⟨j,hj⟩⟩)
  exact Bound.zero _ _

omit [CharP K p] in
lemma constant (w : α → ℤ) (g : GroupAt ι p K) :
    Wide w 0 0 (act (C : K →+* Poly α K) g) := by
  refine ⟨fun i => Range.constant (g.x i) w,?_⟩
  intro I
  rw [mul_zero,add_zero]
  exact Range.constant (g.z I) w

omit [CharP K p] in
lemma ones (w : α → ℤ) (g : GroupAt ι p K) :
    Wide w 1 1 (act (C : K →+* Poly α K) g) :=
  ⟨fun i => ((constant w g).shift i).mono (by decide),fun I =>
    ((constant w g).coeff I).mono (by simp; omega)⟩

omit [CharP K p] in
lemma step (e : Option ι) {t : RingAt ι p (Poly α K)} (ht : Range w a t) (d : ℤ) :
    Wide w a d (move e t) := by
  cases e with
  | none =>
    refine ⟨fun _ => Range.zero _ _ _ _,?_⟩
    intro I
    simp only [move,tr,unit]
    split
    · rename_i he
      subst I
      simpa using ht
    exact Range.zero _ _ _ _
  | some i =>
    refine ⟨?_,fun _ => Range.zero _ _ _ _⟩
    intro j
    simp only [move,lin,unitX]
    split
    · exact ht
    exact Range.zero _ _ _ _

omit [CharP K p] in
lemma at_integer (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (w : α → ℤ) (g : G ι ℤ) :
    Wide w 1 1 (integral p (Poly α K) g) := by
  rw [← integral_map (C : K →+* Poly α K)]
  exact ones _ _

end
end GroupGrading
