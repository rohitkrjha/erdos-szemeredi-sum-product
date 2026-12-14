import IntegralTraces

/- Uniform boundedness at bounded weight, including the empty-support case. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace BoundedHeight
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open IntegerDivisors SmallBasis IntegralTraces

def box (n : ℕ) : Finset ℤ := Icc (-(n:ℤ)) (n:ℤ)
def cap (d : ℕ) (C W : ℝ) :=
  ⌈max (Real.exp (C*W)) (d * Real.exp ((d+1)*(C*W+1)))⌉₊

def count (d : ℕ) (C W : ℝ) := (cap d C W + 1) * (2*cap d C W + 1)^d

lemma box_card (n : ℕ) : (box n).card = 2*n+1 := by
  rw [box,Int.card_Icc]
  omega

lemma mem_box {z : ℤ} {n : ℕ} (h : |(z:ℝ)| ≤ n) : z ∈ box n := by
  obtain ⟨ha,hb⟩ := abs_le.mp h
  exact mem_Icc.mpr ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩

lemma in_span_nat {ι : Type} (b : ι → F) (m : ℕ) (hx : x ∈ spanOf b) :
    (m:F)*x ∈ spanOf b := by
  simpa [nsmul_eq_mul] using (spanOf b).toAddSubmonoid.nsmul_mem hx m

lemma distinguish {ι : Type} {b : ι → F} {H : ℝ} (h : Frame b E H)
    (hx : x ∈ spanOf b) (hy : y ∈ spanOf b)
    (hi : IsIntegral ℤ x) (hj : IsIntegral ℤ y) (he : column b x = column b y) :
    x = y := by
  apply sub_eq_zero.mp
  apply h.separate ((spanOf b).sub_mem hx hy)
  intro i
  rw [mul_sub,map_sub,← tr_cast ((h.integral i).mul hi),
    ← tr_cast ((h.integral i).mul hj)]
  exact sub_eq_zero.mpr (congrArg (Int.cast : ℤ → ℚ) (congrFun he i))

/-- A cardinality bound independent of the discriminant. -/
theorem bounded (h : Lists E d n M C θ S U r R) (hC : 0 ≤ C)
    (hd : Module.finrank ℚ F ≤ d) (hw : wt S r ≤ W) :
    E.card ≤ count d C W := by
  have hW := (wt_nonneg S r).trans hw
  let H := C*W+1
  have hH : 0 ≤ H := by unfold H; positivity
  have hs : ∀ x : F, ∃ m : ℕ, x ∈ E →
      0 < m ∧ Real.log m ≤ C*W ∧ Small ((m:F)*x) H := by
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨m,hm⟩ := source h hC hx hw
      exact ⟨m,fun _ => hm⟩
    · exact ⟨1,fun hi => (hx hi).elim⟩
  choose D hD using hs
  obtain ⟨k,hk,b,hb,_⟩ := make_frame hH hd (E := E)
    (fun x hx => ⟨D x,(hD x hx).1,(hD x hx).2.2⟩)
  let g := fun x => ((D x:F)*x)
  let f := fun x => (D x,column b (g x))
  have hin : ∀ x ∈ E, g x ∈ spanOf b := fun x hx => in_span_nat b _ (hb.covers x hx)
  have hi : Set.InjOn f ↑E := by
    intro x hx y hy he
    have hm : D x = D y := (Prod.mk.inj he).1
    have hxy := distinguish hb (hin x hx) (hin y hy) (hD x hx).2.2.1
      (hD y hy).2.2.1 (Prod.mk.inj he).2
    unfold g at hxy
    rw [← hm] at hxy
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (hD x hx).1.ne') hxy
  let N := cap d C W
  have hl : max (Real.exp (C*W)) (d*Real.exp ((d+1)*H)) ≤ (N:ℝ) := Nat.le_ceil _
  obtain ⟨h1,h2⟩ := max_le_iff.mp hl
  let T := range (N+1) ×ˢ Fintype.piFinset (fun _ : Option (Fin k) => box N)
  have ht : E.image f ⊆ T := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨hm,he,hs'⟩ := hD x hx
    have he' : (D x:ℝ) ≤ N := by
      rw [← Real.exp_log (Nat.cast_pos.mpr hm : (0:ℝ) < D x)]
      exact (Real.exp_le_exp.mpr he).trans h1
    apply mem_product.mpr
    refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp he')),?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_box
    have hs'' : Small (b i) (d*H) := ⟨hb.integral i,hb.arch i⟩
    apply (tr_size (hs''.mul hs') hd).trans
    rw [← show ((d:ℝ)+1)*H = d*H+H by ring]
    exact h2
  rw [← card_image_of_injOn hi]
  apply (card_le_card ht).trans
  unfold T
  rw [card_product,card_range,Fintype.card_piFinset,prod_const,card_univ,
    Fintype.card_option,Fintype.card_fin,box_card]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)

end
end BoundedHeight
