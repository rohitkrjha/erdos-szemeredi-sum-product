import IntegerDivisors

/- A common denominator at the selected places turns relative classes into additive congruences. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace IntegralContacts
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open IntegerDivisors
variable {K : ℕ}
def depth (r : Place F → ℕ) (n : ℕ) (θ : ℝ) (v : Place F) :=
  ⌈(n:ℝ) * θ * r v⌉₊
def den (U : Finset (Place F)) (r : Place F → ℕ) (K : ℕ) :=
  divisor U (fun v => K*r v)
def largePole (r : Place F → ℕ) (K : ℕ) (x : F) (v : Place F) :=
  K*r v < (placeOrd v x).natAbs
def reducedList (D : ℕ) (R : Place F → Finset F) (v : Place F) :=
  ((R v).image fun t => (D:F)*t).filter (fun t => valAt v t ≤ 1)
def Contact (U : Finset (Place F)) (r : Place F → ℕ) (d n : ℕ) (θ : ℝ)
    (x : F) (P : Place F → Finset F) :=
  ∃ A ⊆ U, 8*d*wt A r ≤ wt U r ∧
    ∀ v ∈ U, v ∉ A → ∃ t ∈ P v, Near (valAt v) (depth r n θ v) x t

lemma wt_monotone (h : U ⊆ S) (r : Place F → ℕ) : wt U r ≤ wt S r :=
  WeightedPlaces.total_sub h (WeightedPlaces.weight_nonneg (fun v _ => (logSize_pos v).le) r)

lemma wt_union (S U : Finset (Place F)) (r : Place F → ℕ) :
    wt (S ∪ U) r ≤ wt S r + wt U r := by
  have h : wt (S ∪ U) r + wt (S ∩ U) r = wt S r + wt U r :=
    sum_union_inter
  exact le_trans (le_add_of_nonneg_right (wt_nonneg _ _)) h.le

lemma lower_depth (U : Finset (Place F)) (r : Place F → ℕ) (n : ℕ) (θ : ℝ) :
    n*θ*wt U r ≤ wt U (depth r n θ) := by
  unfold wt WeightedPlaces.total WeightedPlaces.weight
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (logSize_pos v).le

lemma upper_depth (hθ : θ ≤ 1) (n : ℕ) (U : Finset (Place F)) (r : Place F → ℕ) :
    wt U (depth r n θ) ≤ n * wt U r := by
  rw [← wt_scale]
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (logSize_pos v).le
  apply Nat.cast_le.mpr
  apply Nat.ceil_le.mpr
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) hθ)
    (Nat.cast_nonneg _)

lemma pole_cost (hu : U ⊆ S) (r : Place F → ℕ) (K : ℕ) (x : F) :
    K * wt (U.filter (largePole r K x)) r ≤ cost S x := by
  rw [← wt_scale]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ((filter_subset (largePole r K x) U).trans hu)
    (fun v _ _ => mul_nonneg (logSize_pos v).le (Nat.cast_nonneg _)))
  apply sum_le_sum
  intro v hv
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (le_of_lt (show K*r v < (placeOrd v x).natAbs from (mem_filter.mp hv).2)))
    (logSize_pos v).le

lemma clear_poles (h : Lists E d n M C θ S U r R) (hx : x ∈ E)
    (hK : 16*d*C ≤ K*θ) (hk : 0 < K) :
    16*d*wt (U.filter (largePole r K x)) r ≤ wt U r := by
  have hh := (pole_cost h.sub r K x).trans (h.height _ hx)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0:ℝ) < K)
  linarith only [mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 16*d by positivity),
    mul_le_mul_of_nonneg_right hK (wt_nonneg S r),
    mul_le_mul_of_nonneg_left h.large (Nat.cast_nonneg K : (0:ℝ) ≤ K)]

lemma move {D : F} {g : ℤ} (he : valAt v (D*x) ≤ 1) (hy : y ≠ 0)
    (hg : 0 < g) (hh : LocalSumProduct.Rel (valAt v) g x y) :
    valAt v (D*y) ≤ 1 ∧ Near (valAt v) g (D*x) (D*y) := by
  have hu : valAt v (x/y) = 1 := by
    have h0 : valAt v (x/y-1) < valAt v 1 := lt_of_le_of_lt hh (by
      rw [map_one,← WithZero.exp_zero,WithZero.exp_lt_exp]
      omega)
    exact ((valAt v).map_eq_of_sub_lt h0).trans (map_one _)
  have hm : D*y*(x/y) = D*x := by rw [mul_assoc,mul_div_cancel₀ x hy]
  rw [← hm,map_mul,hu,mul_one] at he
  refine ⟨he,?_⟩
  unfold Near
  rw [show D*x-D*y = D*y*(x/y-1) by rw [mul_sub,hm,mul_one],map_mul]
  exact (mul_le_of_le_one_left zero_le he).trans hh

lemma depth_le {g : ℤ} (hp : 0 < (n:ℝ)*θ*r v)
    (hg : (n:ℝ)*θ*r v ≤ (g:ℝ)) : 0 < g ∧ (depth r n θ v : ℤ) ≤ g := by
  have hn : 0 < g := by exact_mod_cast hp.trans_le hg
  have h : depth r n θ v ≤ g.toNat := by
    apply Nat.ceil_le.mpr
    rw [← Int.cast_natCast g.toNat,Int.toNat_of_nonneg hn.le]
    exact hg
  omega

lemma clean_card (h : Lists E d n M C θ S U r R) (D : ℕ) (hv : v ∈ U) :
    (reducedList D R v).card ≤ M :=
  (card_filter_le ..).trans (card_image_le.trans (h.centres v hv).2)

lemma log_den (U : Finset (Place F)) (r : Place F → ℕ) (K : ℕ) :
    Real.log (den U r K) = K * wt U r := by
  rw [den,log_divisor,wt_scale]

theorem clean (h : Lists E d n M C θ S U r R) (hn : 0 < n)
    (hθ : 0 < θ) (hK : 16*d*C ≤ K*θ) (hk : 0 < K) (hx : x ∈ E) :
    Contact U r d n θ ((den U r K:F)*x) (reducedList (den U r K) R) := by
  let A := exceptions U r n θ x R
  let B := U.filter (largePole r K x)
  refine ⟨A ∪ B,union_subset (filter_subset _ _) (filter_subset _ _),?_,?_⟩
  · have h1 : 16*d*wt A r ≤ wt U r := h.errors _ hx
    have h2 : 16*d*wt B r ≤ wt U r := clear_poles h hx hK hk
    linarith only [h1,h2,mul_le_mul_of_nonneg_left (wt_union A B r)
      (show (0:ℝ) ≤ 8*d by positivity)]
  intro v hv hbad
  have ha : Close v (n*θ*r v) x (R v) := by
    by_contra hc
    exact hbad (mem_union_left _ (mem_filter.mpr ⟨hv,hc⟩))
  have hb : (placeOrd v x).natAbs ≤ K*r v := by
    by_contra! he
    exact hbad (mem_union_right _ (mem_filter.mpr ⟨hv,he⟩))
  have h0 : x ≠ 0 := fun hz => h.nz (hz ▸ hx)
  have hl : valAt v ((den U r K:F)*x) ≤ 1 :=
    times_small (divisor_bound v hv (fun v => K*r v)) h0 (by omega)
  obtain ⟨t,ht,g,hg,he⟩ := ha
  have hp := h.pos v hv
  obtain ⟨hg0,hdep⟩ := depth_le (by positivity) hg
  have ht' : t ≠ 0 := fun hz => (h.centres _ hv).1 (hz ▸ ht)
  obtain ⟨h1,h2⟩ := move hl ht' hg0 he
  exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ ht,h1⟩,weaken h2 hdep⟩

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
lemma wt_biUnion (A : ι → Finset (Place F)) (r : Place F → ℕ) (t : Finset ι) :
    wt (t.biUnion A) r ≤ ∑ j ∈ t, wt (A j) r := by
  induction t using Finset.induction_on with
  | empty => simp [wt,WeightedPlaces.total]
  | @insert j t hj ih =>
    rw [show (insert j t).biUnion A = A j ∪ t.biUnion A by ext v; simp,sum_insert hj]
    exact (wt_union ..).trans (add_le_add le_rfl ih)

lemma add_close {k : ℤ} {a b x y : F} (ha : Near (valAt v) k a x)
    (hb : Near (valAt v) k b y) : Near (valAt v) k (a+b) (x+y) := by
  unfold Near
  rw [show a+b-(x+y) = a-x+(b-y) by ring]
  exact (valAt v).map_add_le ha hb

lemma mult_close {k : ℤ} {a : F} (ha : valAt v a ≤ 1)
    (h : Near (valAt v) k x y) : Near (valAt v) k (a*x) (a*y) := by
  unfold Near
  rw [← mul_sub,map_mul]
  exact (mul_le_of_le_one_left zero_le ha).trans h

omit [Fintype ι] in
lemma sum_close {k : ℤ} {a b : ι → F}
    (h : ∀ j, Near (valAt v) k (a j) (b j)) (t : Finset ι) :
    Near (valAt v) k (∑ j ∈ t, a j) (∑ j ∈ t, b j) := by
  induction t using Finset.induction_on with
  | empty => simp [Near]
  | @insert j t hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact add_close (h j) ih

omit [Fintype ι] in
lemma sum_local {a : ι → F} (h : ∀ j, valAt v (a j) ≤ 1) (t : Finset ι) :
    valAt v (∑ j ∈ t, a j) ≤ 1 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    rw [sum_insert hj]
    exact (valAt v).map_add_le (h j) ih

def combos (b : ι → F) (P : Place F → Finset F) (v : Place F) :=
  (Fintype.piFinset (fun _ : ι => P v)).image (fun z => ∑ j, b j * z j)

lemma combo_size {P : Place F → Finset F} (b : ι → F) (hp : (P v).card ≤ M) :
    (combos b P v).card ≤ M ^ Fintype.card ι := by
  apply card_image_le.trans
  rw [Fintype.card_piFinset,prod_const,card_univ]
  exact Nat.pow_le_pow_left hp _

lemma combo_local (b : ι → F) (h : ∀ j, IsIntegral ℤ (b j))
    (D : ℕ) (R : Place F → Finset F) {t : F} (ht : t ∈ combos b (reducedList D R) v) :
    valAt v t ≤ 1 := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ht
  apply sum_local
  intro j
  rw [map_mul]
  have hb : valAt v (b j) ≤ 1 :=
    v.valuation_le_one (K := F) (⟨b j,h j⟩ : 𝓞 F)
  exact (mul_le_of_le_one_left zero_le hb).trans
    (mem_filter.mp (Fintype.mem_piFinset.mp hf j)).2

lemma combine {z b : ι → F} {P : Place F → Finset F}
    (hz : ∀ j, Contact U r d n θ (z j) P)
    (hb : ∀ j, IsIntegral ℤ (b j)) (hd : 0 < d) (hi : Fintype.card ι ≤ d) :
    Contact U r 1 n θ (∑ j, b j * z j) (combos b P) := by
  choose A hA using hz
  refine ⟨univ.biUnion A,biUnion_subset.mpr (fun j _ => (hA j).1),?_,?_⟩
  · rw [Nat.cast_one,mul_one]
    have hx : 8*d*wt (univ.biUnion A) r ≤ (Fintype.card ι:ℝ) * wt U r := by
      apply le_trans (mul_le_mul_of_nonneg_left (wt_biUnion A r univ) (by positivity))
      rw [mul_sum,← card_univ,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun j _ => (hA j).2.1
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ) < d)
    linarith only [hx,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (wt_nonneg U r)]
  · intro v hv hn
    have hh := fun j => (hA j).2.2 v hv (fun hj => hn
      (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩))
    choose g hg using hh
    refine ⟨∑ j, b j*g j,mem_image.mpr ⟨g,Fintype.mem_piFinset.mpr
      (fun j => (hg j).1),rfl⟩,sum_close (fun j => ?_) _⟩
    exact mult_close (v.valuation_le_one (K := F) (⟨b j,hb j⟩ : 𝓞 F)) (hg j).2

end
end IntegralContacts
