import IntegralTraces
import PatternModuli

/- Rational coordinates with uniformly bounded integer numerators and a common nonzero denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace IntegerRows
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open SmallBasis IntegralTraces IntegerDivisors IntegralContacts PatternModuli
variable {ι : Type} [Fintype ι] {b : ι → F} {H : ℝ} {K : ℕ}

def limit (d : ℕ) (C : ℝ) (K : ℕ) := 4*d*(C+1)+K+1

def factor (d : ℕ) (C : ℝ) (K : ℕ) :=
  d*(2*d+2*limit d C K) + d*C

def value (b : ι → F) (D : ℕ) (z : ι → F) := ∑ j, b j * ((D:F)*z j)

lemma multi_denom {z : ι → F} (h : Lists E d n M C θ S U r R)
    (hC : 0 ≤ C) (hi : Fintype.card ι ≤ d) (hz : ∀ i, z i ∈ E) :
    ∃ m : ℕ, 0 < m ∧ Real.log m ≤ d*C*wt S r ∧
      ∀ i, IsIntegral ℤ ((m:F)*z i) := by
  choose D hD using fun i => denominator h (hz i)
  refine ⟨∏ j, D j,prod_pos fun i _ => (hD i).1,?_,?_⟩
  · rw [Nat.cast_prod,Real.log_prod (fun i _ => Nat.cast_ne_zero.mpr (hD i).1.ne')]
    apply (sum_le_sum (fun i _ => (hD i).2.1)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
      (mul_nonneg hC (wt_nonneg _ _))
  intro i
  obtain ⟨m,he⟩ := dvd_prod_of_mem D (mem_univ i)
  rw [he,Nat.cast_mul,mul_comm (D i:F),mul_assoc]
  exact (isIntegral_natCast _).mul (hD i).2.2

lemma value_mem {z : ι → F} (hb : Frame b E H)
    (hz : ∀ i, z i ∈ E) (D : ℕ) : value b D z ∈ spanOf b := by
  apply (spanOf b).sum_mem
  intro j _
  apply hb.closed j
  simpa [nsmul_eq_mul] using (spanOf b).toAddSubmonoid.nsmul_mem (hb.covers _ (hz j)) D

lemma value_int {z : ι → F} (hb : Frame b E H)
    {m : ℕ} (hi : ∀ i, IsIntegral ℤ ((m:F)*z i)) (D : ℕ) :
    IsIntegral ℤ ((m:F)*value b D z) := by
  unfold value
  rw [mul_sum]
  apply IsIntegral.sum
  intro i _
  rw [show (m:F)*(b i*(D*z i)) = b i*(D*((m:F)*z i)) by ring]
  exact (hb.integral i).mul ((isIntegral_natCast _).mul (hi i))

lemma value_bound {z : ι → F} (hb : Frame b E (d*(C*W+1)))
    (hi : Fintype.card ι ≤ d) (hz : ∀ j, ∀ σ : F →+* ℂ, ‖σ (z j)‖ ≤ 2)
    (hw : 1 ≤ W) (hC : 0 ≤ C)
    {m D : ℕ} (hm : 0 < m) (hm' : Real.log m ≤ d*C*W)
    (hD : 0 < D) (hD' : Real.log D ≤ K*W) (σ : F →+* ℂ) :
    ‖σ ((m:F)*value b D z)‖ ≤ Real.exp (limit d C K * W) := by
  let T := d*C*W + (d*(C*W+1)+(K*W+1))
  unfold value
  rw [mul_sum,map_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans (sum_le_sum (g := fun _ => Real.exp T) ?_)
  · rw [sum_const,card_univ,nsmul_eq_mul]
    have hd : (Fintype.card ι:ℝ) ≤ Real.exp d := (Nat.cast_le.mpr hi).trans
      (by linarith [Real.add_one_le_exp (d:ℝ)])
    apply le_trans (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    unfold T limit
    have hw' : 0 ≤ W := by linarith
    linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg d : (0:ℝ) ≤ d),
      show (0:ℝ) ≤ d*C*W by positivity]
  intro i _
  simp only [T,map_mul,norm_mul,Real.exp_add]
  exact mul_le_mul ((small_nat hm hm').2 σ) (mul_le_mul (hb.arch i σ)
    (mul_le_mul ((small_nat hD hD').2 σ) ((hz i σ).trans (by linarith [Real.exp_one_gt_d9]))
      (norm_nonneg _) (Real.exp_pos _).le)
    (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le

omit [Fintype ι] in
lemma widen (hb : Frame b E (d*(C*W+1))) (hc : 0 ≤ C) (hw : 1 ≤ W)
    (K : ℕ) : Frame b E (limit d C K * W) := by
  refine ⟨hb.independent,hb.integral,?_,hb.one,hb.covers,hb.closed⟩
  intro i σ
  apply (hb.arch _ _).trans
  apply Real.exp_le_exp.mpr
  unfold limit
  have hw' : 0 ≤ W := by linarith
  linarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg d : (0:ℝ) ≤ d),
    show (0:ℝ) ≤ d*C*W by positivity,show (0:ℝ) ≤ K*W by positivity]

/-- One integral set of homogeneous coordinates for a point in the span. -/
lemma coordinates (h : Frame b E H) (hd : Module.finrank ℚ F ≤ d)
    (hH : 0 ≤ H) (hx : x ∈ spanOf b)
    {m : ℕ} (hm : 0 < m) (hs : Small ((m:F)*x) H) :
    ∃ (a : ι → ℤ) (q : ℤ), q ≠ 0 ∧ (∑ j, (a j:F)*b j) = (q:F)*x ∧
      (∀ i, |(a i:ℝ)| ≤ Real.exp (d*(2*d+(H+H)))) ∧
      |(q:ℝ)| ≤ Real.exp (d*(2*d+(H+H))) * m := by
  let G := gram b
  let y := (m:F)*x
  have hy : y ∈ spanOf b := by
    simpa [y,nsmul_eq_mul] using (spanOf b).toAddSubmonoid.nsmul_mem hx m
  obtain ⟨hg,ha⟩ := cramer_bounds h hs hH hd
  refine ⟨G.cramer (column b y),G.det * m,
    mul_ne_zero (gram_nonzero h) (Nat.cast_ne_zero.mpr hm.ne'),?_,ha,?_⟩
  · rw [Int.cast_mul,Int.cast_natCast,mul_assoc]
    exact reconstruction h hy hs.1
  · rw [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)

def Represents (b : ι → F) (x : F) (a : ι → ℤ) (q : ℤ) (H : ℝ) : Prop :=
  q ≠ 0 ∧ (∑ j, (a j:F) * b j) = (q:F)*x ∧
    (∀ i, |(a i:ℝ)| ≤ Real.exp H) ∧ |(q:ℝ)| ≤ Real.exp H

theorem one_row {z : ι → F} (h : Lists E d n M C θ S U r R) (hC : 0 ≤ C)
    (hd : Module.finrank ℚ F ≤ d) (hw : 1 ≤ W) (he : W = wt S r)
    (hb : Frame b E (d*(C*W+1))) (K : ℕ) (hz : ∀ j, z j ∈ E) :
    ∃ a q, Represents b (value b (den U r K) z) a q (factor d C K * W) := by
  have hi := hb.independent.fintype_card_le_finrank.trans hd
  obtain ⟨m,hm,hm',hint⟩ := multi_denom h hC hi hz
  rw [← he] at hm'
  let D := den U r K
  have hD : 0 < D := divisor_pos _ _
  have hD' : Real.log D ≤ K*W := by
    unfold D
    rw [log_den,he]
    exact mul_le_mul_of_nonneg_left (wt_monotone h.sub _) (Nat.cast_nonneg _)
  let L := limit d C K * W
  have h0 : 0 ≤ W := by linarith
  have hl : 0 ≤ L := by unfold L limit;positivity
  have hs : Small ((m:F)*value b D z) L := ⟨value_int hb hint D,value_bound hb hi
    (fun j => h.arch _ (hz j)) hw hC hm hm' hD hD'⟩
  obtain ⟨a,q,hq,hx,ha,hy⟩ := coordinates (widen hb hC hw K) hd hl (value_mem hb hz D) hm hs
  have ht : d*(2*d+(L+L)) + d*C*W ≤ factor d C K * W := by
    unfold factor L
    linarith only [mul_le_mul_of_nonneg_left hw (show (0:ℝ) ≤ (d:ℝ)^2 by positivity)]
  refine ⟨a,q,hq,hx,?_,?_⟩
  · intro i
    exact (ha i).trans (Real.exp_le_exp.mpr ((le_add_of_nonneg_right
      (show (0:ℝ) ≤ d*C*W by positivity)).trans ht))
  apply hy.trans
  apply le_trans _ (Real.exp_le_exp.mpr ht)
  rw [Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [← Real.exp_log (Nat.cast_pos.mpr hm : (0:ℝ) < m)]
  exact Real.exp_le_exp.mpr hm'

abbrev Row (m : ℕ) := Option (Option (Fin m)) → ℤ

def Realizes {m : ℕ} (b : Option (Fin m) → F) (E : Finset F) (D : ℕ)
    (a : Row m) :=
  ∃ z : Option (Fin m) → F, (∀ i, z i ∈ E) ∧ a none ≠ 0 ∧
    ∑ j, (a (some j):F)*b j = (a none:F)*value b D z

def Strong {m : ℕ} (A : Row m → Prop) (d n M : ℕ) (W θ : ℝ) :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (a : I → Row m), (∀ i, A (a i)) →
    ∃ g w t, Scheme I (Fin m) ((M+1)^d)
      (fun i => a i (some none)) (fun i => a i none) (fun i k => a i (some (some k)))
      g w t ∧ (∀ ν, Real.log (g ν) ≤ n*W) ∧ n*θ^2*W ≤ 2*d*Real.log (univ.lcm g : ℕ)

lemma strong_rows {m : ℕ} {b : Option (Fin m) → F}
    (h : Lists E d n M C θ S U r R) (hd : Module.finrank ℚ F ≤ d)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hn : 0 < n)
    (hK : 16*d*C ≤ K*θ) (hk : 0 < K)
    (hb : Frame b E H) (h1 : b none = 1) :
    Strong (Realizes b E (den U r K)) d n M (wt S r) θ := by
  let D := den U r K
  let P := combos b (reducedList D R)
  have hi := hb.independent.fintype_card_le_finrank.trans hd
  have hd' : 0 < d := Module.finrank_pos.trans_le hd
  have hP : ∀ v ∈ U, (P v).card ≤ (M+1)^d := fun v hv =>
    (combo_size b ((clean_card h D hv).trans (Nat.le_succ M))).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hi)
  intro I _ _ a ha
  choose z hz using ha
  let Y := fun i => value b D (z i)
  have hy : ∀ i, (a i (some none):F) +
      ∑ j, (a i (some (some j)):F)*b (some j) = (a i none:F)*Y i := by
    intro i
    simpa only [Fintype.sum_option,h1,mul_one] using (hz i).2.2
  apply make_scheme hy (fun j => hb.integral (some j)) hd hθ hθ' h.large
    (wt_monotone h.sub _) hP (fun v _ _ hv => combo_local b hb.integral _ _ hv)
  intro i
  exact combine (fun j => clean h hn hθ hK hk ((hz i).1 j))
    hb.integral hd' hi

structure RowFamily (E : Finset F) (d m n M : ℕ) (A W θ : ℝ)
    (b : Option (Fin m) → F) (D : ℕ) : Prop where
  dim : m+1 ≤ d
  pos : 0 < D
  frame : ∃ H : ℝ, Frame b E H
  solve : ∀ z : Option (Fin m) → F, (∀ i, z i ∈ E) →
    ∃ a q, Represents b (value b D z) a q (A * W)
  strength : Strong (Realizes b E D) d n M W θ

theorem family (h : Lists E d n M C θ S U r R) (hC : 0 ≤ C)
    (hd : Module.finrank ℚ F ≤ d) (ht : 0 < θ) (ht' : θ ≤ 1) (hn : 0 < n)
    (hK : 16*d*C ≤ K*θ) (hk : 0 < K) (hw : 1 ≤ wt S r) :
    ∃ m b D, RowFamily E d m n M (factor d C K) (wt S r) θ b D := by
  have he : ∀ x ∈ E, ∃ k : ℕ, 0 < k ∧ Small ((k:F)*x) (C*wt S r+1) := by
    intro x hx
    obtain ⟨k,hk,_,he⟩ := source h hC hx le_rfl
    exact ⟨k,hk,he⟩
  have hW := wt_nonneg S r
  obtain ⟨m,hm,b,hb,h1⟩ := make_frame (by positivity) hd he
  exact ⟨m,b,den U r K,hm,divisor_pos _ _,⟨_,hb⟩,
    fun _ hz => one_row h hC hd hw rfl hb K hz,
    strong_rows h hd ht ht' hn hK hk hb h1⟩

end
end IntegerRows
