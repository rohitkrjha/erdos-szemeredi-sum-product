import WittGrading

/- The signed estimates on Witt coordinates also hold over finite
fields. Lift coefficients to an infinite extension and use injectivity. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace FiniteGrading
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittTools WittGrading

variable {p n : ℕ} [Fact p.Prime]
variable {α β K L : Type} [Field K] [Field L] [CharP K p]
variable {w : α → ℤ} {a c : ℤ} {x y : WP p n α K}

def Range (w : α → ℤ) (a : ℤ) (x : WP p n α K) := Gr w a 0 x

omit [CharP K p] in
lemma lift_iff (φ : K →+* L) :
    Range w a (change p n (MvPolynomial.map φ) x) ↔ Range w a x := by
  constructor
  · intro h i j hj
    refine h i j ?_
    rw [WittTools.change_apply,mem_support_iff,coeff_map]
    exact (map_ne_zero_iff _ φ.injective).mpr (mem_support_iff.mp hj)
  exact fun h i => (h i).transfer φ

lemma Range.combine (hx : Range w a x) (hy : Range w a y) (r : Bool) :
    Range w a (op r x y) := by
  let φ := algebraMap K (AlgebraicClosure K)
  rw [← lift_iff φ] at hx hy ⊢
  have hh := Gr.combine hx hy le_rfl r
  unfold op at *
  cases r <;> simpa [Range] using hh

lemma Range.mul (hx : Range w a x) (hy : Range w c y) :
    Range w (a+c) (x*y) := by
  let φ := algebraMap K (AlgebraicClosure K)
  rw [← lift_iff φ] at hx hy ⊢
  rw [map_mul]
  exact Gr.mul hx hy le_rfl

lemma Range.add (hx : Range w a x) (hy : Range w a y) : Range w a (x+y) := hx.combine hy false
lemma Range.sub (hx : Range w a x) (hy : Range w a y) : Range w a (x-y) := hx.combine hy true

omit [CharP K p] in
lemma Range.zero (p n : ℕ) [Fact p.Prime] (w : α → ℤ) (a : ℤ) :
    Range w a (0 : WP p n α K) := Gr.zero p n w a 0

lemma Range.neg (hx : Range w a x) : Range w a (-x) := by
  simpa only [zero_sub] using (Range.zero p n w a).sub hx

lemma Range.sum {s : Finset β} {f : β → WP p n α K}
    (hf : ∀ i ∈ s, Range w a (f i)) : Range w a (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Range.zero p n w a
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf _ (mem_insert_of_mem hj))

lemma Range.prod {s : Finset β} {f : β → WP p n α K} {A : β → ℤ}
    (hf : ∀ i ∈ s, Range w (A i) (f i)) :
    Range w (∑ i ∈ s, A i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,prod_empty]; exact Gr.one p n w 0
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hf i (mem_insert_self ..)).mul (ih fun j hj => hf _ (mem_insert_of_mem hj))

omit [CharP K p] [Fact p.Prime] in
lemma precise : Range w a x ↔ ∀ i : Fin n, Bound w (a*(p:ℤ)^i.val) (x.coeff i) := by
  simp [Range,Gr]

omit [CharP K p] [Fact p.Prime] in
lemma Range.slot (hx : Range w a x) (i : Fin n) :
    Bound w (a*(p:ℤ)^i.val) (x.coeff i) := precise.mp hx i

omit [CharP K p] [Fact p.Prime] in
lemma Range.mono (hx : Range w a x) (h : a ≤ c) : Range w c x := Gr.mono hx h

omit [CharP K p] in
lemma Range.constant (x : W p n K) (w : α → ℤ) : Range w 0 (change p n C x) := by
  rw [precise]
  intro i
  rw [zero_mul,change_apply]
  exact Bound.const _ _ 

omit [CharP K p] in
lemma Range.base {f : MvPolynomial α K} (p n : ℕ) [Fact p.Prime] (h : Bound w a f) :
    Range w a (digit p n 0 f) := by
  rw [precise]
  intro i
  rw [coeff_digit]
  split
  · rename_i he
    rwa [he,pow_zero,mul_one]
  exact Bound.zero _ _

end
end FiniteGrading
