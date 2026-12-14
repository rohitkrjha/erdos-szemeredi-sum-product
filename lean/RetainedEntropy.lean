import RectanglePartitions
import SeparateHistories

/- Conditional entropy after discarding easy rectangles and retaining dyadic scales. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace RetainedEntropy
noncomputable section
open Classical Finset FiniteInformation TailWeights RectanglePartitions

variable {Ω A B C D E : Type} {s t : Finset Ω} {p : Ω → A} {i j : Ω}
variable {U : Ω → A} {W : Ω → B} {X : Ω → C} {ℓ : Ω → D} {f : Ω → E}
variable {δ e L H R : ℝ}

def mask (t : Finset Ω) (q : Ω → A) (i : Ω) : A × Option Ω :=
  (q i, if i ∈ t then none else some i)

lemma mask_prior (t s : Finset Ω) (q : Ω → A) : det s (mask t q) q :=
  fun _ _ _ _ h => (Prod.mk.inj h).1

lemma mask_bad (h : i ∉ t) (hi : i ∈ s) (q : Ω → A) :
    co s (mask t q) i = 1 := by
  apply fixed_co hi
  intro j _ hj
  have he : (if j ∈ t then none else some j) = (if i ∈ t then none else some i) :=
    (Prod.mk.inj hj).2
  rw [ite_eq_right h] at he
  split at he
  · contradiction
  exact Option.some.inj he

lemma mask_vol (ht : t ⊆ s) (q : Ω → A) :
    vol t q ≤ vol s (mask t q) := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg ht (f := fun i => Real.log
    (co s (mask t q) i)) (fun _ hi _ => Real.log_nonneg (co_one hi _)))
  apply sum_le_sum
  intro i hi
  apply Real.log_le_log (co_pos hi q)
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro j hj
  obtain ⟨hj,eq⟩ := cell_iff.mp hj
  exact cell_iff.mpr ⟨ht hj,by simp only [mask,eq,ite_eq_left hj,ite_eq_left hi]⟩

lemma info_sub (ht : t ⊆ s) (u : Ω → A) (f : Ω → E) :
    info t f u ≤ info s f u := by
  rcases eq_empty_or_nonempty t with rfl|⟨i,hi⟩
  · simpa [info,vol] using nonneg s f u
  let g : Ω → Bool := fun i => decide (i ∈ t)
  have ht' : cell s g true = t := by
    ext j
    simp [cell,g,and_iff_right_of_imp (show j ∈ t → j ∈ s from fun hj => ht hj)]
  have he : true ∈ s.image g := mem_image.mpr ⟨i,ht hi,by simp [g,hi]⟩
  apply le_trans _ (FiniteInformation.monotone (f := f) (s := s)
    (p := pair g u) second_det)
  have hd : @image Ω Bool (fun _ _ => Classical.propDecidable _) g s = s.image g := by congr; exact Subsingleton.elim _ _
  rw [← cells_info,hd]
  simpa only [ht'] using single_le_sum (f := fun a => info (cell s g a) f u)
    (fun _ _ => nonneg ..) he

lemma vol_ent (s : Finset Ω) (g : Ω → A) :
    vol s g + ent s g = s.card * Real.log s.card := by
  have ha : vol s (null Ω) = s.card * Real.log s.card := by
    simp [vol,co,cell,null]
  have hb : vol s (pair (null Ω) g) = vol s g :=
    same_vol second_det (pair_det (fun _ _ _ _ _ => rfl) (obs_self s g))
  unfold ent info
  rw [ha,hb]
  ring

lemma vol_lower (s : Finset Ω) (g : Ω → A) :
    s.card * (Real.log s.card - Real.log (s.image g).card) ≤ vol s g := by
  linarith [vol_ent s g,ent_size s g]

lemma vol_restrict (ht : t ⊆ s) (g : Ω → A) :
    t.card * (Real.log s.card - Real.log (s.image g).card) - s.card ≤ vol t g := by
  rcases eq_empty_or_nonempty t with rfl|hne
  · simp [vol]
  have hp : (0:ℝ) < t.card := Nat.cast_pos.mpr (card_pos.mpr hne)
  have hq : (0:ℝ) < s.card := hp.trans_le (Nat.cast_le.mpr (card_le_card ht))
  have h : (t.card:ℝ) * (Real.log s.card - Real.log t.card) ≤ s.card := by
    have hx := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hx
    have hy := mul_le_mul_of_nonneg_left hx hp.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hp.ne'] at hy
    linarith
  have hy := Real.log_le_log (show (0:ℝ) < (t.image g).card from
    Nat.cast_pos.mpr (card_pos.mpr (hne.image g)))
    (Nat.cast_le.mpr (card_le_card (image_mono g ht)))
  linarith [mul_le_mul_of_nonneg_left hy hp.le,vol_lower t g]

lemma retained (ht : t ⊆ s) (h : info t f (pair W ℓ) ≤ t.card * H) :
    t.card * (Real.log s.card - Real.log (s.image W).card - H) - s.card -
      info s ℓ W ≤ vol s (mask t (pair (pair W ℓ) f)) := by
  apply le_trans _ (mask_vol ht _)
  have hv := vol_restrict ht W
  have hu := info_sub ht W ℓ
  unfold info at h hu ⊢
  linarith

lemma cells_card (s : Finset Ω) (p : Ω → A) :
    ∑ a ∈ s.image p, ((cell s p a).card : ℝ) = s.card := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using by_cells s p (fun _ => (1:ℝ))

lemma cells_mass (s : Finset Ω) (p : Ω → A) (P : Ω → Prop) :
    ∑ a ∈ s.image p, mass (cell s p a) P = mass s P :=
  by_cells s p (bit P)

lemma mass_glue {P : Ω → Prop} (h : ∀ a, mass (cell s p a) P ≤
    R * (cell s p a).card) : mass s P ≤ R * s.card := by
  rw [← cells_mass s p,← cells_card s p,mul_sum]
  exact sum_le_sum fun a _ => h a

lemma mass_union {Λ : Type} [Fintype Λ] {P : Λ → Ω → Prop}
    (h : ∀ a, mass s (P a) ≤ R) :
    mass s (fun i => ∃ a, P a i) ≤ Fintype.card Λ * R := by
  let B := fun a => s.filter (P a)
  have hs : (s.filter (fun i => ∃ a, P a i)) ⊆ univ.biUnion B := by
    intro i hi
    obtain ⟨hi,a,ha⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨a,mem_univ a,mem_filter.mpr ⟨hi,ha⟩⟩
  rw [SeparateHistories.mass_of_decision]
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le))
  rw [Nat.cast_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ)
    (f := fun a => ((B a).card:ℝ)) (g := fun _ => R)
    (fun a _ => by simpa only [mass_card,B] using h a)

lemma split_upper {P : Ω → Prop} {G : ℝ} (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hp : Real.log s.card ≤ G)
    (h : ∀ a, info (cell s ℓ a) X U ≤ (cell s ℓ a).card * H ∨
      ((cell s ℓ a).card:ℝ) ≤ mass (cell s ℓ a) P + R * (cell s ℓ a).card)
    (hR : 0 ≤ R) :
    info s X U ≤ info s ℓ U + s.card*H + (mass s P + R*s.card)*G := by
  have hv : info s X U ≤ info s ℓ U + info s X (pair ℓ U) := by
    apply (sub_info _ _ _ _).trans
    exact add_le_add le_rfl (FiniteInformation.monotone
      (pair_det second_det first_det))
  apply hv.trans
  rw [← cells_info,add_assoc]
  apply add_le_add le_rfl
  rw [← cells_card s ℓ,← cells_mass s ℓ,mul_sum,← sum_add_distrib,sum_mul,
    sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro a ha
  rcases h a with he|hb
  · exact he.trans (le_add_of_nonneg_right (mul_nonneg
      (add_nonneg (mass_nonneg ..) (mul_nonneg hR (Nat.cast_nonneg _))) hG))
  have hlog : Real.log (cell s ℓ a).card ≤ G := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact (Real.log_le_log (co_pos hi ℓ)
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))).trans hp
  apply le_add_of_nonneg_of_le (mul_nonneg (Nat.cast_nonneg _) hH)
  exact (conditioning ..).trans ((marginal_le ..).trans
    ((mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hb hG)))

lemma vector_info {Λ : Type} [Fintype Λ] {d M : ℕ} (hd : Fintype.card Λ ≤ d)
    (hm : 1 ≤ M) (g : Ω → Λ → ℤ)
    (cover : ∀ a, ∀ y, ∀ k : Λ, ∃ S : Finset ℤ, S.card ≤ M ∧
      ∀ i ∈ s, ℓ i = a → W i = y → g i k ∈ S) :
    info s g (pair W ℓ) ≤ s.card * Real.log (↑(M^d) : ℝ) := by
  apply info_of_list
  intro i _
  choose R hR using cover (ℓ i) (W i)
  have hs : (blocks s (pair W ℓ) i).image g ⊆ Fintype.piFinset R := by
    intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    obtain ⟨hj,he⟩ := cell_iff.mp hj
    obtain ⟨h1,h2⟩ := Prod.mk.inj he
    exact Fintype.mem_piFinset.mpr (fun k => (hR k).2 j hj h2 h1)
  apply Nat.cast_le.mpr
  apply (card_le_card hs).trans
  rw [Fintype.card_piFinset]
  exact (prod_le_prod (s := univ) (f := fun k => (R k).card) (g := fun _ => M)
    (fun k _ => (hR k).1)).trans (by
      rw [prod_const,card_univ]; exact Nat.pow_le_pow_right hm hd)

def allowance (δ : ℝ) : ℝ := δ^2 / 1000

lemma allowance_pos (hδ : 0 < δ) : 0 < allowance δ := by
  unfold allowance
  positivity

lemma arithmetic {r t u v x y P T : ℝ}
    (hδ : 0 < δ) (hone : δ ≤ 1) (hL : 0 < L) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hR : R ≤ δ/16) (hH : H ≤ δ*L/8) (hT : T ≤ δ*L/2)
    (hc : r + u + v ≤ 4*allowance δ*r*L)
    (hx : r * (δ*L) ≤ x) (hy : δ*L ≤ y)
    (ha : x ≤ u+r*H+(t+R*r)*(3*L))
    (hb : t * (y - T) - r - v ≤ P) :
    50 * allowance δ * r * L ≤ P := by
  have h : allowance δ ≤ δ/1000 := by unfold allowance; nlinarith
  have h1 := mul_le_mul_of_nonneg_right h (show 0 ≤ r * L by positivity)
  have h2 := mul_le_mul_of_nonneg_right hR (show 0 ≤ r*L by positivity)
  have h3 := mul_le_mul_of_nonneg_left hH hr
  have ht' : δ*r/6 ≤ t := by
    apply le_of_mul_le_mul_right _ hL
    linarith
  have hh := mul_le_mul_of_nonneg_right ht' (show 0 ≤ δ*L by positivity)
  have hq := mul_le_mul_of_nonneg_left (show δ*L/2 ≤ y - T by linarith) ht
  unfold allowance at hc ⊢
  linarith

structure Scarcity (s : Finset Ω) (X : Ω → C) (U : Ω → A) (W : Ω → B) (δ L : ℝ) :
    Prop where
  positive : 0 < δ
  atMost : δ ≤ 1
  height : 0 < L
  size : Real.log s.card ≤ 3*L
  sumSmall : s.card * (δ*L) ≤ info s X U
  prodSmall : δ*L ≤ Real.log s.card - Real.log (s.image W).card

/-- The cost of revealing a partition and the dyadic scales still leaves a positive
fraction of the original logarithmic uncertainty in each putative counterexample. -/
theorem surviving {c T : ℝ} {P : Ω → Prop}
    (h : Scarcity s X U W δ L) (hR : 0 ≤ R) (hR' : R ≤ δ/16)
    (hH : 0 ≤ H) (hH' : H ≤ δ*L/8) (hT : T ≤ δ*L/2)
    (hc : 1+8/c ≤ allowance δ*L)
    (hh : info s ℓ U + info s ℓ W ≤
      allowance δ * (s.card * Real.log s.card) + s.card * (8/c))
    (he : ∀ a, info (cell s ℓ a) X U ≤ (cell s ℓ a).card * H ∨
      ((cell s ℓ a).card:ℝ) ≤ mass (cell s ℓ a) P + R * (cell s ℓ a).card)
    (hf : info (s.filter P) f (pair W ℓ) ≤ (s.filter P).card * T) :
    50 * allowance δ * s.card * L ≤ vol s (mask (s.filter P) (pair (pair W ℓ) f)) := by
  have ht := split_upper (show 0 ≤ 3*L by linarith [h.height]) hH h.size he hR
  rw [mass_card] at ht
  have hp : 0 ≤ allowance δ * s.card :=
    mul_nonneg (allowance_pos h.positive).le (Nat.cast_nonneg _)
  have hcost : (s.card:ℝ) + info s ℓ U + info s ℓ W ≤ 4*allowance δ*s.card*L := by
    linarith [mul_le_mul_of_nonneg_left h.size hp,mul_le_mul_of_nonneg_left hc
      (Nat.cast_nonneg s.card : (0:ℝ) ≤ s.card)]
  exact arithmetic h.positive h.atMost h.height (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (nonneg ..) (nonneg ..) hR' hH' hT hcost h.sumSmall h.prodSmall ht
    (retained (filter_subset _ _) hf)

end
end RetainedEntropy
