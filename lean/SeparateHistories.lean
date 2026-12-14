import TailPosterior

/- A simultaneous two-history refinement for every integer-valued observation. The input variables are independent on the entire original sample. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace SeparateHistories
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open TailCoding TailContraction TailPosterior

variable {D E : Type} {X : Ω → D} {Z : Ω → E} {x z : Ω → ℤ}
variable {u : Ω → B} {w : Ω → C} {e δ γ : ℝ} {R : ℕ}

lemma median (s : Finset Ω) (x : Ω → ℤ) :
    ∃ m : ℤ, 2 * (s.filter fun i => m < x i).card ≤ s.card ∧
      2 * (s.filter fun i => x i < m).card ≤ s.card := by
  rcases eq_empty_or_nonempty s with rfl | hs
  · exact ⟨0,by simp⟩
  let lo := fun a => s.filter fun i => x i ≤ a
  let high := s.filter fun j => s.card ≤ 2 * (lo (x j)).card
  obtain ⟨i,hi,hmax⟩ := exists_max_image s x hs
  have hmax' : lo (x i) = s := filter_true_of_mem (fun j hj => hmax j hj)
  have hh : high.Nonempty := ⟨i,mem_filter.mpr ⟨hi,by rw [hmax']; omega⟩⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image high x hh
  refine ⟨x k,?_,?_⟩
  · have h := (mem_filter.mp hk).2
    have hsum := card_filter_add_card_filter_not (s := s) (fun i => x i ≤ x k)
    simp only [not_le] at hsum
    unfold lo at h
    omega
  · let T := s.filter fun j => x j < x k
    rcases eq_empty_or_nonempty T with ht | ht
    · rw [show s.filter (fun j => x j < x k) = ∅ from ht]
      simp
    obtain ⟨i,hi,hmax⟩ := exists_max_image T x ht
    have hs' : T ⊆ lo (x i) :=
      fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,hmax j hj⟩
    change 2 * T.card ≤ s.card
    by_contra! h
    have he := (mem_filter.mp hi).2
    have hh' : i ∈ high := mem_filter.mpr ⟨(mem_filter.mp hi).1,by
      have := card_le_card hs'; omega⟩
    exact (not_lt.mpr (hmin i hh')) he

lemma mass_of_decision (s : Finset Ω) (b : Ω → Prop) [DecidablePred b] :
    mass s b = ((s.filter b).card : ℝ) := by
  rw [mass_card]
  have h : @filter Ω b (fun i => Classical.propDecidable (b i)) s =
      @filter Ω b inferInstance s := by congr
  rw [h]

lemma center (s : Finset Ω) (u : Ω → B) (x : Ω → ℤ) :
    ∃ m : B → ℤ, centered s u (fun i => x i - m (u i)) := by
  choose m hm using fun a => median (cell s u a) x
  refine ⟨m,?_⟩
  intro i hi
  have h1 := (hm (u i)).1
  have h2 := (hm (u i)).2
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left
      (mass_mono (s := blocks s u i) (c := fun j => m (u i) < x j)
        (fun j hj he => by
          change 0 < x j - m (u j) at he
          rw [(cell_iff.mp hj).2] at he
          omega)) (by norm_num : (0:ℝ) ≤ 2))
    rw [mass_of_decision]
    unfold blocks co
    exact_mod_cast h1
  · apply le_trans (mul_le_mul_of_nonneg_left
      (mass_mono (s := blocks s u i) (c := fun j => x j < m (u i))
        (fun j hj he => by
          change x j - m (u j) < 0 at he
          rw [(cell_iff.mp hj).2] at he
          omega)) (by norm_num : (0:ℝ) ≤ 2))
    rw [mass_of_decision]
    unfold blocks co
    exact_mod_cast h2

/-- Constants chosen before the sample or the valuation. -/
structure Parameters (e : ℝ) where
  L : ℝ
  K : ℕ
  γ : ℝ
  δ : ℝ
  epos : 0 < e
  large : 2000 ≤ L * e
  Lge : 1 ≤ L
  rare : 0 < γ
  upper : γ ≤ Real.exp (-L) / L^2
  cap : L^2 ≤ K
  pos : 0 < δ
  small : 100*δ ≤ e*γ
  short : δ^2 < 1/4

def constants (he : 0 < e) : Parameters e := by
  let L := max 1 (2000/e)
  let γ := Real.exp (-L) / L^2
  let δ := min (e*γ/100) (1/4)
  have hL : 1 ≤ L := le_max_left _ _
  have hp : 0 < L := by linarith
  have hg : 0 < γ := by unfold γ; positivity
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨L,⌈L^2⌉₊,γ,δ,he,?_,hL,hg,le_rfl,Nat.le_ceil _,hd,?_,?_⟩
  · exact (div_le_iff₀ he).mp (le_max_right _ _)
  · have : δ ≤ e*γ/100 := min_le_left _ _
    linarith
  · have : δ ≤ 1/4 := min_le_right _ _
    nlinarith

def bound (c : Parameters e) : ℝ := 28 * c.K
def tolerance (c : Parameters e) : ℝ := c.δ^2

lemma bound_ge_one (c : Parameters e) : 1 ≤ bound c := by
  have h : (1 : ℝ) ≤ c.K := (one_le_pow₀ c.Lge).trans c.cap
  unfold bound
  linarith

lemma tolerance_range (c : Parameters e) : 0 < tolerance c ∧ tolerance c < 1/4 :=
  ⟨pow_pos c.pos _,c.short⟩

def CutAll (s : Finset Ω) (p : Ω → A) (X : Ω → D) (Z : Ω → E)
    (u : Ω → B) (w : Ω → C) (e : ℝ) :=
  ∀ (f g : Ω → Fin 3), det s X f → det s Z g →
    e * (info s f u + info s g w) ≤ info s (pair f g) p

lemma cuts_apply (hc : CutAll s p X Z u w e) (hx : det s X x) (hz : det s Z z) :
    Cuts s p u w x z e := by
  intro t
  exact hc _ _ (fun _ hi _ hj h => congrArg (signAt t) (hx _ hi _ hj h))
    (fun _ hi _ hj h => congrArg (signAt t) (hz _ hi _ hj h))

theorem all_scales (c : Parameters e) (hi : Indep s X Z)
    (hu : det s X u) (hw : det s Z w)
    (hxu : det s p u) (hzw : det s p w) (hc : CutAll s p X Z u w e)
    (hx : det s X x) (hz : det s Z z) (hy : det s p (fun i => x i + z i)) :
    ∃ R : ℕ, Variation s p z (bound c) (tolerance c) R := by
  obtain ⟨m,hm⟩ := center s u x
  obtain ⟨n,hn⟩ := center s w z
  let U := fun i => x i - m (u i)
  let V := fun i => z i - n (w i)
  have hU : det s X U := by
    intro i hi j hj h
    unfold U
    rw [hx i hi j hj h,hu i hi j hj h]
  have hV : det s Z V := by
    intro i hi j hj h
    unfold V
    rw [hz i hi j hj h,hw i hi j hj h]
  have hY : det s p (fun i => U i + V i) := by
    intro i hi j hj h
    have hsum : x i + z i = x j + z j := hy i hi j hj h
    change U i + V i = U j + V j
    unfold U V
    rw [hxu i hi j hj h,hzw i hi j hj h]
    omega
  obtain ⟨R,hR⟩ := at_quantile hi hu hw hU hV hxu hzw hY hm hn
    (cuts_apply hc hU hV) c.epos c.large c.Lge c.rare c.upper c.cap c.pos c.small
  refine ⟨R,transport hR ?_⟩
  intro i hi j hj h
  unfold V
  rw [hzw i hi j hj h]
  omega

/-- One refinement gives moment and spread control simultaneously for all
additive integer-valued observations. Both constants are independent of the sample. -/
theorem refine_simultaneously [Fintype Ω] (c : Parameters e)
    (hi : Indep s X Z) (hinj : det s (pair p Z) id)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ u w : Ω → Finset Ω, det s X u ∧ det s Z w ∧
    let P := publicLabel s b p u w
    det s P (pair p (pair u w)) ∧
    (∀ i ∈ s, co s P i = 1 ∨ b ≤ Real.log (co s P i)) ∧
    info s Z p - s.card*b - e*(ent s X + ent s Z) ≤ info s Z P ∧
    ∀ x z : Ω → ℤ, det s X x → det s Z z → det s p (fun i => x i + z i) →
      ∃ R : ℕ, Variation s P z (bound c) (tolerance c) R := by
  obtain ⟨u,w,hu,hw,hP,hsize,hcost,hc⟩ :=
    separate_histories s p X Z hinj hb c.epos.le
  refine ⟨u,w,hu,hw,hP,hsize,hcost,?_⟩
  intro x z hx hz hy
  exact all_scales c hi hu hw (hP.trans (second_det.trans first_det))
    (hP.trans (second_det.trans second_det))
    (fun f g hf hg => hc f g hf hg) hx hz (hP.trans (first_det.trans hy))

abbrev Refined (Ω A : Type) := (A × Finset Ω × Finset Ω) × Option Ω

section Products
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

lemma independent_inputs (a : I → D) (c : J → E) :
    Indep (univ : Finset ((I × J) × K)) (fun i => a i.1.1) (fun i => c i.1.2) := by
  intro f g hf hg
  rcases isEmpty_or_nonempty I with hI|hI
  · simp
  rcases isEmpty_or_nonempty J with hJ|hJ
  · simp
  rcases isEmpty_or_nonempty K with hK|hK
  · simp
  let A := fun i => f ((i, hJ.some), hK.some)
  let B := fun j => g ((hI.some, j), hK.some)
  have he : f = (fun v : (I × J) × K => A v.1.1) :=
    funext fun v => hf v (mem_univ _) _ (mem_univ _) rfl
  have hk : g = (fun v : (I × J) × K => B v.1.2) :=
    funext fun v => hg v (mem_univ _) _ (mem_univ _) rfl
  rw [he,hk]
  simp only [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul,
    sum_const,nsmul_eq_mul,← mul_sum,← sum_mul]
  ring

variable {F : Type} [Field F]

/-- Application to independent field inputs. The integer-valued observations
need only be additive on products from the given supports. -/
theorem product_scale (param : Parameters e) (a : I → F) (c : J → F)
    (p : ((I × J) × K) → A)
    (hinj : det univ (pair p (fun v => c v.1.2)) id)
    (ht : det univ p (fun v => a v.1.1 * c v.1.2))
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ P : ((I × J) × K) → Refined ((I × J) × K) A,
    det univ P p ∧
    (∀ i, co univ P i = 1 ∨ b ≤ Real.log (co univ P i)) ∧
    info univ (fun v => c v.1.2) p - (Fintype.card ((I × J) × K) : ℝ) * b -
      e * (ent (univ : Finset ((I × J) × K)) (fun v => a v.1.1) +
        ent (univ : Finset ((I × J) × K)) (fun v => c v.1.2)) ≤
      info univ (fun v => c v.1.2) P ∧
    ∀ μ : F → ℤ, (∀ i j, μ (a i * c j) = μ (a i) + μ (c j)) →
      ∃ R : ℕ, Variation univ P (fun v => μ (c v.1.2)) (bound param) (tolerance param) R := by
  obtain ⟨u,w,_,_,hP,hsize,hcost,hv⟩ :=
    refine_simultaneously param (independent_inputs (K := K) a c) hinj hb
  let Q := publicLabel univ b p u w
  refine ⟨Q,hP.trans first_det,fun i => hsize i (mem_univ _),?_,?_⟩
  · simpa only [card_univ] using hcost
  · intro μ hμ
    have hy : det univ p (fun v => μ (a v.1.1) + μ (c v.1.2)) := by
      intro i hi j hj h
      show μ (a i.1.1) + μ (c i.1.2) = μ (a j.1.1) + μ (c j.1.2)
      rw [← hμ,← hμ]
      exact congrArg μ (ht i hi j hj h)
    obtain ⟨R,hr⟩ := hv (fun v => μ (a v.1.1)) (fun v => μ (c v.1.2))
      (fun i hi j hj h => congrArg μ h) (fun i hi j hj h => congrArg μ h) hy
    exact ⟨R,hr⟩

end Products

end
end SeparateHistories
