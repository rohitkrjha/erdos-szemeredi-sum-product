import TailWeights

/- A two-observation partition lemma on finite rectangles. Costs are unnormalized natural entropies. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace RectanglePartitions
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
variable {I J D E : Type} {r t : Finset (I × J)} {a : I × J}
variable {X : I × J → D} {U : I × J → A} {W : I × J → B}
variable {e c H : ℝ}
 
def Box (r : Finset (I × J)) : Prop :=
  ∀ i ∈ r, ∀ j ∈ r, (i.1,j.2) ∈ r

def Preserves (t : Finset (I × J)) (f : I × J → E) : Prop :=
  ∀ i ∈ t, ∀ j ∈ t, f i = f j → f (i.1,j.2) = f i

def Big (r t : Finset (I × J)) (c : ℝ) : Prop :=
  c * r.card ≤ (t.card : ℝ)

def Easy (X : I × J → D) (U : I × J → A) (H : ℝ) (r : Finset (I × J)) : Prop :=
  info r X U ≤ r.card * H

def Gain (U : I × J → A) (W : I × J → B) (e c : ℝ)
    (t : Finset (I × J)) (f : I × J → E) : Prop :=
  Preserves t f ∧ det t W f ∧
  info t f U + (8 / c) * t.card ≤ e * ent t f

def Hard (X : I × J → D) (U : I × J → A) (W : I × J → B) (e c H : ℝ)
    (r : Finset (I × J)) : Prop :=
  Box r ∧ ¬Easy X U H r ∧ ∀ t ⊆ r, Box t → Big r t c →
    ¬Easy X U H t ∧ ∀ (E : Type) (f : I × J → E), ¬ Gain U W e c t f

def grant (X : I × J → D) (U : I × J → A) (H c : ℝ) (t : Finset (I × J)) : ℝ :=
  if Easy X U H t then 8/c else 0

abbrev Flags := Bool × Bool
def flag (t : Finset (I × J)) (i : I × J) : Flags :=
  (decide (i.1 ∈ t.image Prod.fst),decide (i.2 ∈ t.image Prod.snd))
def focus : Flags := (true,true)

lemma box_product (s : Finset I) (v : Finset J) : Box (s ×ˢ v) := by
  intro i hi j hj
  exact mem_product.mpr ⟨(mem_product.mp hi).1,(mem_product.mp hj).2⟩

lemma box_univ [Fintype I] [Fintype J] : Box (univ : Finset (I × J)) :=
  fun _ _ _ _ => mem_univ _

lemma Box.product (hr : Box r) : (r.image Prod.fst) ×ˢ (r.image Prod.snd) = r := by
  ext a
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := mem_product.mp h
    obtain ⟨i,hi,hi'⟩ := mem_image.mp h1
    obtain ⟨j,hj,hj'⟩ := mem_image.mp h2
    simpa only [hi',hj',Prod.mk.eta] using hr i hi j hj
  · intro ha
    exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_image_of_mem _ ha⟩

lemma Preserves.left {f : I × J → E} (ht : Box t) (h : det t Prod.fst f) : Preserves t f := by
  intro i hi j hj _
  exact h _ (ht i hi j hj) _ hi rfl

lemma Box.cell_box (hr : Box r) {f : I × J → E} (hf : Preserves r f) (v : E) :
    Box (cell r f v) := by
  intro i hi j hj
  obtain ⟨hi,hi'⟩ := cell_iff.mp hi
  obtain ⟨hj,hj'⟩ := cell_iff.mp hj
  exact cell_iff.mpr ⟨hr i hi j hj,(hf i hi j hj (hi'.trans hj'.symm)).trans hi'⟩

lemma flag_splice (t : Finset (I × J)) {i j : I × J} (h : flag t i = flag t j) :
    flag t (i.1,j.2) = flag t i :=
  Prod.ext rfl (Prod.mk.inj h).2.symm

lemma flag_iff (ht : Box t) (a : I × J) : flag t a = focus ↔ a ∈ t := by
  simp only [flag,focus,Prod.mk.injEq,decide_eq_true_eq]
  exact mem_product.symm.trans (by rw [ht.product])

lemma select (ht : Box t) (hst : t ⊆ r) : cell r (flag t) focus = t := by
  ext i
  rw [cell_iff,flag_iff ht]
  exact ⟨And.right,fun h => ⟨hst h,h⟩⟩

lemma flag_mem [DecidableEq Flags] (ht : Box t) (hst : t ⊆ r) (hne : t.Nonempty) : focus ∈ r.image (flag t) :=
  let ⟨i,hi⟩ := hne
  mem_image.mpr ⟨i,hst hi,(flag_iff ht i).mpr hi⟩

lemma proper {f : Ω → E} (h : ¬ det s (null Ω) f) (v : E) :
    cell s f v ⊂ s := by
  refine ⟨filter_subset _ _,fun he => h ?_⟩
  intro i hi j hj _
  exact (cell_iff.mp (he hi)).2.trans (cell_iff.mp (he hj)).2.symm

lemma four_cost [Fintype E] (hb : Fintype.card E ≤ 4) (r : Finset (I × J)) (g : I × J → E) : ent r g ≤ r.card * (4 : ℝ) := by
  rcases eq_empty_or_nonempty r with rfl|hr
  · simp [ent,info,vol]
  have hp : (0:ℝ) < (r.image g).card :=
    Nat.cast_pos.mpr (card_pos.mpr (hr.image _))
  have hm : ((r.image g).card:ℝ) ≤ 4 := by
    exact_mod_cast (show (r.image g).card ≤ 4 from
      (card_le_univ _).trans hb)
  have hl : Real.log ((r.image g).card:ℝ) ≤ 4 := by
    linarith [Real.log_le_sub_one_of_pos hp]
  exact (ent_size _ _).trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

lemma flag_info (r t : Finset (I × J)) (U : I × J → A) (W : I × J → B) :
    info r (flag t) U + info r (flag t) W ≤ 8 * r.card := by
  have h := four_cost (by decide : Fintype.card Flags ≤ 4) r (flag t)
  linarith [conditioning r (flag t) U, conditioning r (flag t) W]

lemma grant_nonneg (hc : 0 < c) (r : Finset (I × J)) :
    0 ≤ grant X U H c r := by
  unfold grant
  split <;> positivity

lemma grant_le (hc : 0 < c) (r : Finset (I × J)) :
    grant X U H c r ≤ 8/c := by
  unfold grant
  split
  · rfl
  · positivity

lemma credit_nonneg (hc : 0 < c) (r : Finset (I × J)) (f : I × J → E) :
    0 ≤ credit (grant X U H c) r f :=
  sum_nonneg fun _ _ => grant_nonneg hc _

lemma Big.pay (ht : Big r t c) (hc : 0 < c) : 8 * (r.card : ℝ) ≤ 8/c * t.card := by
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr (by unfold Big at ht; linarith)

lemma Big.nonempty (hb : Big r t c) (hc : 0 < c) (hr : r.Nonempty) : t.Nonempty := by
  have hn : (0:ℝ) < (r.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hr)
  exact card_pos.mp (Nat.cast_pos.mp ((mul_pos hc hn).trans_le hb))

lemma grant_zero (hr : ¬ Easy X U H r) (c : ℝ) : grant X U H c r = 0 := by
  rw [grant, ite_eq_right hr]

lemma heavy_step (hc : 0 < c) (he : 0 ≤ e) (hr : ¬ Easy X U H r) (ht : Box t)
    (hst : t ⊆ r) (hb : Big r t c) (h : Easy X U H t) :
    Step U W e (grant X U H c) r (flag t) := by
  have hm : 8 / c * t.card ≤ credit (grant X U H c) r (flag t) := by
    calc
      _ = ∑ _i ∈ t, 8 / c := by rw [sum_const, nsmul_eq_mul,mul_comm]
      _ = ∑ i ∈ t, grant X U H c (blocks r (flag t) i) := by
        apply sum_congr rfl
        intro i hi
        rw [blocks,(flag_iff ht i).mpr hi,select ht hst,grant,ite_eq_left h]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => grant_nonneg hc _)
  unfold Step
  rw [grant_zero hr c,mul_zero,add_zero]
  exact (sub_le_self _ (mul_nonneg he (nonneg ..))).trans
    ((flag_info r t U W).trans ((hb.pay hc).trans hm))

lemma heavy_nontrivial (hr : ¬ Easy X U H r) (ht : Box t)
    (hst : t ⊆ r) (hne : t.Nonempty) (h : Easy X U H t) :
    ¬ det r (null (I × J)) (flag t) := by
  obtain ⟨j,hj⟩ := hne
  intro hd
  have he : r = t := Subset.antisymm
    (fun i hi => (flag_iff ht i).mp ((hd i hi j (hst hj) rfl).trans ((flag_iff ht j).mpr hj))) hst
  exact hr (he.symm ▸ h)

def refineOn (f : I × J → E) (v : Flags) (i : I × J) : Option E :=
  if v = focus then some (f i) else none

def refineFlag (t : Finset (I × J)) (f : I × J → E) :=
  branch (flag t) (refineOn f)

lemma focus_eq {f : I × J → E} (ht : Box t) {i : I × J} (hi : i ∈ t) :
    refineFlag t f i = (focus, some (f i)) := by
  simp [refineFlag,branch,pair,refineOn,(flag_iff ht i).mpr hi]

lemma preserves_refine {f : I × J → E} (ht : Box t)
    (hp : Preserves t f) : Preserves r (refineFlag t f) := by
  intro i _ j _ h
  have he : flag t i = flag t j := (Prod.mk.inj h).1
  have hf := flag_splice t he
  by_cases hi : flag t i = focus
  · have h1 := (flag_iff ht i).mp hi
    have h2 := (flag_iff ht j).mp (he.symm.trans hi)
    rw [focus_eq ht h1, focus_eq ht h2] at h
    have hh : f i = f j := Option.some.inj (Prod.mk.inj h).2
    rw [focus_eq ht (ht i h1 j h2),focus_eq ht h1,hp i h1 j h2 hh]
  · simp only [refineFlag,branch,pair,refineOn,hf,ite_eq_right hi]

lemma refine_info (f : I × J → E) (ht : Box t) (hst : t ⊆ r) (hne : t.Nonempty)
    (V : I × J → C) :
    info r (refineFlag t f) V = info r (flag t) V + info t f V := by
  rw [refineFlag,branch_info,sum_eq_single focus]
  · rw [select ht hst]
    congr 1
    apply info_equiv
    · intro i _ j _ h
      simpa [refineOn] using h
    · intro i _ j _ h
      simp [refineOn,h]
  · intro a _ ha
    exact zero (s := cell r (flag t) a) (p := V) (f := refineOn f a)
      (fun _ _ _ _ _ => by simp [refineOn,ha])
  · intro h
    exact (h (@flag_mem I J r t (fun _ _ => Classical.propDecidable _) ht hst hne)).elim

lemma good_step {f : I × J → E} (hc : 0 < c) (he : 0 ≤ e) (hr : ¬ Easy X U H r)
    (ht : Box t) (hst : t ⊆ r) (hb : Big r t c) (hne : t.Nonempty)
    (h : Gain U W e c t f) :
    Step U W e (grant X U H c) r (refineFlag t f) := by
  have ec : ent r (refineFlag t f) = ent r (flag t) + ent t f :=
    refine_info f ht hst hne (null _)
  unfold Step
  rw [refine_info f ht hst hne U,refine_info f ht hst hne W,
      zero h.2.1,grant_zero hr c,ec,mul_zero]
  have hv : 0 ≤ e * ent r (flag t) := mul_nonneg he (nonneg ..)
  apply le_trans _ (credit_nonneg hc _ _)
  linarith only [hv,h.2.2,flag_info r t U W,hb.pay hc]

lemma good_nontrivial {f : I × J → E} (hc : 0 < c)
    (ht : Box t) (hst : t ⊆ r) (hne : t.Nonempty)
    (h : Gain U W e c t f) :
    ¬ det r (null (I × J)) (refineFlag t f) := by
  intro hd
  have hf : det t (null (I × J)) f := by
    intro i hi j hj _
    have hv := hd i (hst hi) j (hst hj) rfl
    rw [focus_eq ht hi,focus_eq ht hj] at hv
    exact Option.some.inj (Prod.mk.inj hv).2
  have he : ent t f = 0 := zero hf
  have hn : info t f U + (8/c) * t.card > 0 :=
    add_pos_of_nonneg_of_pos (nonneg ..)
      (mul_pos (by positivity) (Nat.cast_pos.mpr (card_pos.mpr hne)))
  have hm := h.2.2
  rw [he,mul_zero] at hm
  exact hn.not_ge hm

lemma easy_empty (X : I × J → D) (U : I × J → A) (H : ℝ) : Easy X U H ∅ := by
  simp [Easy,info,vol]

theorem divide (X : I × J → D) (U : I × J → A) (W : I × J → B)
    (H : ℝ) (hc : 0 < c) (he : 0 ≤ e) (hr : Box r) :
    ∃ ℓ : I × J → Finset (I × J),
      info r ℓ U + info r ℓ W ≤ e * (r.card * Real.log r.card) + r.card * (8 / c) ∧
      ∀ i ∈ r, Easy X U H (blocks r ℓ i) ∨ Hard X U W e c H (blocks r ℓ i) := by
  let Leaf := fun s => Easy X U H s ∨ Hard X U W e c H s
  have move : ∀ s, Box s → Leaf s ∨ ∃ (F : Type) (f : I × J → F),
      Step U W e (grant X U H c) s f ∧
      ∀ a ∈ s.image f, cell s f a ⊂ s ∧ Box (cell s f a) := by
    intro s hs
    by_cases hh : Easy X U H s
    · exact .inl (.inl hh)
    have hn : s.Nonempty := nonempty_iff_ne_empty.mpr
      (fun h => hh (by rw [h]; apply easy_empty))
    by_cases hl : Hard X U W e c H s
    · exact .inl (.inr hl)
    have hm : ¬ ∀ t ⊆ s, Box t → Big s t c → ¬ Easy X U H t ∧
        ∀ (F : Type) (f : I × J → F), ¬ Gain U W e c t f :=
      fun h => hl ⟨hs,hh,h⟩
    push Not at hm
    obtain ⟨t,hst,ht,hb,hbad⟩ := hm
    have hne := hb.nonempty hc hn
    by_cases h : Easy X U H t
    · exact .inr ⟨Flags,flag t, heavy_step hc he hh ht hst hb h, fun a _ =>
        ⟨proper (heavy_nontrivial hh ht hst hne h) a,
         hs.cell_box (fun _ _ _ _ e => flag_splice t e) _⟩⟩
    obtain ⟨F,f,hf⟩ := hbad h
    exact .inr ⟨Flags × Option F,refineFlag t f, good_step hc he hh ht hst hb hne hf,
      fun a _ => ⟨proper (good_nontrivial hc ht hst hne hf) a,
        hs.cell_box (preserves_refine ht hf.1) _⟩⟩
  obtain ⟨ℓ,hℓ,hl⟩ := affordable_partition U W e (grant X U H c) Box Leaf r hr move
  exact ⟨ℓ,total_cost _ _ _ _ hℓ he (grant_nonneg hc _) (fun _ _ => grant_le hc _),hl⟩

lemma info_of_list {f : Ω → E} {M : ℝ} [DecidableEq E]
    (h : ∀ i ∈ s, (((blocks s p i).image f).card : ℝ) ≤ M) :
    info s f p ≤ s.card * Real.log M := by
  have ht : ∑ a ∈ s.image p, ((cell s p a).card : ℝ) = s.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using by_cells s p (fun _ => (1:ℝ))
  rw [← cells_ent,← ht,sum_mul]
  apply sum_le_sum
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  let B := blocks s p i
  have hp : (0:ℝ) < (B.image f).card :=
    Nat.cast_pos.mpr (card_pos.mpr ((show B.Nonempty from ⟨i,cell_iff.mpr ⟨hi,rfl⟩⟩).image f))
  apply le_trans (ent_size B f)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : @image Ω E (fun _ _ => Classical.propDecidable _) f B = B.image f := by
    congr
    exact Subsingleton.elim _ _
  rw [he]
  exact Real.log_le_log hp (h _ hi)

lemma Hard.no_easy (hr : Hard X U W e c H r) (hst : t ⊆ r) (ht : Box t) (hb : Big r t c) :
    ¬ Easy X U H t :=
  (hr.2.2 _ hst ht hb).1

lemma Hard.no_gain (hr : Hard X U W e c H r) (hst : t ⊆ r) (ht : Box t) (hb : Big r t c)
    (f : I × J → E) : ¬ Gain U W e c t f :=
  (hr.2.2 _ hst ht hb).2 _ f

def Gap (e c : ℝ) (M K : ℕ) :=
  Real.log (16 * (M:ℝ)) + 8/c ≤ e * Real.log (c * K)

lemma gap_exists (e c : ℝ) (he : 0 < e) (hc : 0 < c) (M : ℕ) :
    ∃ K : ℕ, M < K ∧ Gap e c M K := by
  let h := (Real.log (16 * (M:ℝ)) + 8/c) / e
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp h / c)
  refine ⟨n + M + 1,by omega,?_⟩
  have hm : Real.exp h ≤ c*((n+M+1 : ℕ) : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hn.le.trans (Nat.cast_le.mpr (by omega)))
  have ht := Real.log_le_log (Real.exp_pos h) hm
  rw [Real.log_exp] at ht
  unfold Gap
  rw [mul_comm e]
  exact (div_le_iff₀ he).mp ht

lemma choose_thresholds (e c : ℝ) (he : 0 < e) (hc : 0 < c) :
    ∃ K : ℕ → ℕ, StrictMono K ∧ (∀ i, 1 ≤ K i) ∧ ∀ i, Gap e c (K i) (K (i+1)) := by
  choose f hf using gap_exists e c he hc
  let K : ℕ → ℕ := Nat.rec 1 (fun _ x => f x)
  have hm : StrictMono K := strictMono_nat_of_lt_succ (fun i => (hf (K i)).1)
  exact ⟨K,hm,fun i => hm.monotone (Nat.zero_le i),fun i => (hf (K i)).2⟩

theorem Hard.exclude {f : I × J → E} {M K : ℕ}
    (hr : Hard X U W e c H r) (hst : t ⊆ r) (ht : Box t) (hb : Big r t c)
    (he : 0 ≤ e) (hc : 0 < c) (hk : 0 < K) (gap : Gap e c M K)
    (hf : Preserves t f) (hd : det t W f)
    (hm : ∀ i ∈ t, co t f i * K ≤ r.card)
    (hi : info t f U ≤ t.card * Real.log (16 * (M:ℝ))) : False := by
  have hp : 0 < c * K := by positivity
  have hq : (t.card : ℝ) * Real.log (c * K) ≤ ent t f := by
    apply ent_lo _ _ _ hp
    intro i h
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hm i h) hc.le).trans hb
  apply hr.no_gain hst ht hb f
  refine ⟨hf,hd,?_⟩
  have hg := mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg (α := ℝ) t.card)
  linarith only [hg,hi,mul_le_mul_of_nonneg_left hq he]

lemma info_by_hint {f : Ω → D} {g : Ω → E} [DecidableEq E] [DecidableEq D]
    {K V : ℕ} (hg : (s.image g).card ≤ K)
    (hf : ∀ i ∈ s, ((blocks s (pair p g) i).image f).card ≤ V)
    (hk : 0 < K) (hv : 0 < V) :
    info s f p ≤ s.card * Real.log ((V:ℝ) * K) := by
  have h1 : info s g p ≤ s.card * Real.log (K:ℝ) := by
    apply info_of_list
    intro i _
    exact_mod_cast (card_le_card (image_mono g (show blocks s p i ⊆ s from filter_subset _ _))).trans hg
  have h2 : info s f (pair p g) ≤ s.card * Real.log (V:ℝ) :=
    info_of_list (fun i hi => by exact_mod_cast hf i hi)
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith [sub_info s f g p]

lemma Preserves.right {f : I × J → E} (ht : Box t) (h : det t Prod.snd f) : Preserves t f := by
  intro i hi j hj he
  exact (h _ (ht i hi j hj) _ hj rfl).trans he.symm

lemma Box.sub {r₁ : Finset I} {r₂ : Finset J} (hr : Box r)
    (h1 : r₁ ⊆ r.image Prod.fst) (h2 : r₂ ⊆ r.image Prod.snd) : r₁ ×ˢ r₂ ⊆ r := by
  rw [← hr.product]
  exact product_subset_product h1 h2

end
end RectanglePartitions
