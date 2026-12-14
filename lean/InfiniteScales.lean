import ComparisonEngine
import ArchimedeanLabels

/- Dyadic scale lists for one complex embedding of a field, including real embeddings. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace InfiniteScales
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open ArchimedeanLabels RectanglePartitions ComparisonEngine
variable {I J F : Type} [Field F] {r a : Finset I} {b l : Finset J}
variable {x z : I → F} {y : J → F} {K : ℕ → ℕ} {m j n : ℕ} {e c : ℝ}
variable {σ : F →+* ℂ} {α : I → ℕ → ℤ} {β : J → ℕ → ℤ} {f : I → F}

def radAt (j : ℤ) := scale (-j)

def index (z : ℂ) : ℤ :=
  if h : 0 < ‖z‖ then -(exists_mem_Ioc_zpow h (show (1:ℝ) < 2 by norm_num)).choose else 0

lemma rad_pos (j : ℤ) : 0 < radAt j := scale_pos _

lemma rad_anti {i j : ℤ} (h : i ≤ j) : radAt j ≤ radAt i :=
  zpow_le_zpow_right₀ (by norm_num) (neg_le_neg h)

lemma rad_add (i j : ℤ) : radAt (i+j) = radAt i * radAt j := by
  unfold radAt scale
  rw [neg_add,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma rad_times (i : ℤ) (n : ℕ) :
    radAt (i-n) = (2:ℝ)^n * radAt i := by
  rw [sub_eq_add_neg,rad_add,mul_comm]
  simp [radAt,scale]

lemma index_range {z : ℂ} (hz : z ≠ 0) :
    radAt (index z) < ‖z‖ ∧ ‖z‖ ≤ 2 * radAt (index z) := by
  have h := norm_pos_iff.mpr hz
  let hq := exists_mem_Ioc_zpow h (show (1:ℝ) < 2 by norm_num)
  have q : (2:ℝ)^hq.choose < ‖z‖ ∧ ‖z‖ ≤ (2:ℝ)^(hq.choose+1) := hq.choose_spec
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm _ (2:ℝ)] at q
  simpa only [index,dite_eq_left h,radAt,scale,neg_neg] using q

lemma index_ratio {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : index z = index w) :
    1/2 ≤ ‖z/w‖ ∧ ‖z/w‖ ≤ 2 := by
  have h1 := index_range hz
  have h2 := index_range hw
  rw [h] at h1
  rw [norm_div]
  exact ⟨(le_div_iff₀ (norm_pos_iff.mpr hw)).mpr (by linarith),
    (div_le_iff₀ (norm_pos_iff.mpr hw)).mpr (by linarith)⟩

lemma radius_left {z : ℂ} {a b : ℤ} (hz : z ≠ 0) (h : a + 8 < b + index z) :
    ‖z‖ * radAt b ≤ radAt a / 32 := by
  have hq := rad_anti (show a + 6 ≤ index z + b by omega)
  rw [rad_add,rad_add] at hq
  have he : radAt 6 = 1/64 := by norm_num [radAt,scale]
  rw [he] at hq
  linarith [mul_le_mul_of_nonneg_right (index_range hz).2 (rad_pos b).le]

lemma radius_right {z : ℂ} {a b : ℤ} (hz : z ≠ 0) (h : b + index z + 8 < a) :
    32 * radAt a ≤ ‖z‖ * radAt b := by
  have hq := rad_anti (show (index z + b) + 5 ≤ a by omega)
  rw [rad_add,rad_add] at hq
  have he : radAt 5 = 1/32 := by norm_num [radAt,scale]
  rw [he] at hq
  linarith [mul_le_mul_of_nonneg_right (index_range hz).1.le (rad_pos b).le]

lemma radius_wide {z : ℂ} {a b : ℤ} (hz : z ≠ 0) (h : a ≤ b + index z + 8) :
    ‖z‖ * radAt b ≤ 512 * radAt a := by
  have hq := rad_anti (show a - (8:ℕ) ≤ index z + b by omega)
  rw [rad_add,rad_times] at hq
  linarith [mul_le_mul_of_nonneg_right (index_range hz).2 (rad_pos b).le]

structure Chart (σ : F →+* ℂ) (r : Finset I) (f : I → F) (K : ℕ → ℕ) (m : ℕ)
    (α : I → ℕ → ℤ) : Prop where
  scale_at : ∀ j ≤ m, ∀ i ∈ light r f (K m),
    First r (fun u => σ (f u)) (r.card/K j) (σ (f i)) (radAt (α i j))
  same : ∀ i i', f i = f i' → α i = α i'

lemma make_chart (σ : F →+* ℂ) (hr : r.Nonempty) (f : I → F)
    (hK : StrictMono K) (h2 : 2 ≤ K 0) (m : ℕ) :
    ∃ α : I → ℕ → ℤ, Chart σ r f K m α := by
  have h : ∀ t j, ∃ u : ℤ, j ≤ m → (∃ i ∈ light r f (K m), f i = t) →
      First r (fun i => σ (f i)) (r.card/K j) (σ t) (radAt u) := by
    intro t j
    by_cases hh : j ≤ m ∧ (∃ i ∈ light r f (K m), f i = t)
    · obtain ⟨hj,i,hi,rfl⟩ := hh
      have hk : 1 < K j := h2.trans (hK.monotone (Nat.zero_le _))
      have hl : (r.filter fun i' => σ (f i') = σ (f i)).card ≤ r.card/K j := by
        apply le_trans _ (light_at (hK.monotone hj) hi (by omega))
        apply card_le_card
        intro k hh
        obtain ⟨h1,h2⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨h1,σ.injective h2⟩
      obtain ⟨u,hu⟩ := first_exists (s := r) (f := fun i => σ (f i)) (t := σ (f i))
        (Nat.div_lt_self (card_pos.mpr hr) hk) hl
      exact ⟨-u,fun _ _ => by simpa only [radAt,neg_neg] using hu⟩
    · exact ⟨0,fun h1 h2 => (hh ⟨h1,h2⟩).elim⟩
  choose g hg using h
  exact ⟨fun i => g (f i),fun j hj i hi => hg _ _ hj ⟨i,hi,rfl⟩,
    fun i i' he => congrArg g he⟩

def tag (σ : F →+* ℂ) (f : I → F) (α : I → ℕ → ℤ) (j : ℕ) (i : I) :=
  label (-(α i j)) (σ (f i))

lemma Chart.det_tag (h : Chart σ r f K m α) (a : Finset I) (j : ℕ) :
    det a f (tag σ f α j) := by
  intro i _ i' _ he
  unfold tag
  rw [h.same i i' he,he]

lemma Chart.thin (h : Chart σ r f K m α) (hj : j ≤ m)
    (ha : a ⊆ light r f (K m)) : Thin r a (tag σ f α j) (K j) := by
  intro i hi
  apply le_trans _ (label_thin (-(α i j)) (h.scale_at j hj i (ha hi)))
  apply card_le_card
  intro k hk
  obtain ⟨hk,he⟩ := cell_iff.mp hk
  have hj' : -(α k j) = -(α i j) := (Prod.mk.inj he).1
  apply mem_filter.mpr
  refine ⟨light_sub _ _ _ (ha hk),?_⟩
  unfold tag at he
  rw [hj'] at he
  exact he

lemma Chart.representatives (h : Chart σ r f K m α) (hj : j ≤ m)
    (hk : 0 < K j) :
    ∃ g : I → ℂ, ((light r f (K m)).image g).card ≤ K j ∧
      ∀ i ∈ light r f (K m), ‖σ (f i) - g i‖ ≤ 4 * radAt (α i j) := by
  obtain ⟨R,_,hR,hh⟩ := parent_cover (light r f (K m)) (fun i => σ (f i))
    (fun i => radAt (α i j)) (h.scale_at j hj)
  rw [mul_comm] at hR
  have hp : ∀ i, ∃ g : ℂ, i ∈ light r f (K m) →
      g ∈ R.image (fun k => σ (f k)) ∧ ‖σ (f i) - g‖ ≤ 4 * radAt (α i j) := by
    intro i
    by_cases hi : i ∈ light r f (K m)
    · obtain ⟨k,hk,he⟩ := hh i hi
      exact ⟨σ (f k),fun _ => ⟨mem_image_of_mem _ hk,he⟩⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose g hg using hp
  exact ⟨g,(card_le_card (image_subset_iff.mpr (fun i hi => (hg i hi).1))).trans
    (card_image_le.trans (heavy_cap hk hR)),fun i hi => (hg i hi).2⟩

lemma mul_id (σ : F →+* ℂ) (x z : I → F) (y : J → F) (i : I) (k : J) :
    σ (T x z i) = σ (z i) * (σ (x i + y k) - σ (y k)) := by simp [T,mul_comm]

lemma div_id (σ : F →+* ℂ) (x z : I → F) (y : J → F) (i : I) (k : J) (hz : z i ≠ 0) :
    σ (y k) = σ (x i + y k) - σ (T x z i) / σ (z i) := by
  have hn := (map_ne_zero σ).mpr hz
  rw [mul_id σ x z y i k,mul_div_cancel_left₀ _ hn]
  ring

lemma left_count (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m)) (hl : l ⊆ light b y (K m))
    (hα : Chart σ r (T x z) K m α) (hj : j < m)
    (g : J → ℂ) (hg : ∀ k ∈ light b y (K m), ‖σ (y k)-g k‖ ≤ 4*radAt (β k j))
    (hbad : ∀ i ∈ a, ∀ k ∈ l, α i (j+1) + 8 < β k j + index (σ (z i))) :
    ∀ w ∈ a ×ˢ l, ((blocks (a ×ˢ l) (pair (addObs x z y) (col g)) w).image
      (row (tag σ (T x z) α (j+1)))).card ≤ 16 := by
  intro w _
  let C := blocks (a ×ˢ l) (pair (addObs x z y) (col g)) w
  have sub : ∀ i ∈ C, i.1 ∈ a ∧ i.2 ∈ l := fun _ hi => mem_product.mp (cell_iff.mp hi).1
  apply le_trans _ (by decide : 8 ≤ 16)
  apply eight_labels (s := r) (f := fun i => σ (T x z i)) (cap := r.card/K (j+1))
    (x := σ (z w.1) * (σ (x w.1 + y w.2) - g w.2)) C
    (fun i => σ (T x z i.1)) (fun i => -(α i.1 (j+1)))
  · exact fun i hi => hα.scale_at _ hj i.1 (ha (sub i hi).1)
  · intro i hi
    have he := (cell_iff.mp hi).2
    have ht : g i.2 = g w.2 := (Prod.mk.inj he).2
    have hs : x i.1 + y i.2 = x w.1 + y w.2 := (Prod.mk.inj (Prod.mk.inj he).1).1
    have hz : z i.1 = z w.1 := (Prod.mk.inj (Prod.mk.inj he).1).2
    have hn := (map_ne_zero σ).mpr (h.nz i.1 (light_sub _ _ _ (ha (sub i hi).1)))
    rw [← ht,← hs,← hz]
    exact product_estimate (mul_id σ x z y i.1 i.2) (hg i.2 (hl (sub i hi).2))
      (radius_left hn (hbad _ (sub i hi).1 _ (sub i hi).2))

lemma right_count (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m)) (hl : l ⊆ light b y (K m))
    (hβ : Chart σ b y K m β) (hj : j < m)
    (g : I → ℂ) (hg : ∀ i ∈ light r (T x z) (K m),
      ‖σ (T x z i) - g i‖ ≤ 4*radAt (α i j))
    (hbad : ∀ i ∈ a, ∀ k ∈ l, β k (j+1) + index (σ (z i)) + 8 < α i j) :
    ∀ w ∈ a ×ˢ l, ((blocks (a ×ˢ l) (pair (addObs x z y) (row g)) w).image
      (col (tag σ y β (j+1)))).card ≤ 16 := by
  intro w _
  let C := blocks (a ×ˢ l) (pair (addObs x z y) (row g)) w
  have sub : ∀ i ∈ C, i.1 ∈ a ∧ i.2 ∈ l := fun _ hi => mem_product.mp (cell_iff.mp hi).1
  apply le_trans _ (by decide : 8 ≤ 16)
  apply eight_labels (s := b) (f := fun k => σ (y k)) (cap := b.card/K (j+1))
    (x := σ (x w.1 + y w.2) - g w.1 / σ (z w.1)) C
    (fun i => σ (y i.2)) (fun i => -(β i.2 (j+1)))
  · exact fun i hi => hβ.scale_at _ hj i.2 (hl (sub i hi).2)
  · intro i hi
    have he := (cell_iff.mp hi).2
    have ht : g i.1 = g w.1 := (Prod.mk.inj he).2
    have hs : x i.1 + y i.2 = x w.1 + y w.2 := (Prod.mk.inj (Prod.mk.inj he).1).1
    have hz : z i.1 = z w.1 := (Prod.mk.inj (Prod.mk.inj he).1).2
    have hv := h.nz i.1 (light_sub _ _ _ (ha (sub i hi).1))
    have hn := (map_ne_zero σ).mpr hv
    rw [← ht,← hs,← hz]
    exact summand_estimate (div_id σ x z y i.1 i.2 hv) (hg i.1 (ha (sub i hi).1))
      hn (radius_right hn (hbad _ (sub i hi).1 _ (sub i hi).2))

lemma no_mismatch (h : Context r b x z y e c K m)
    (hα : Chart σ r (T x z) K m α) (hβ : Chart σ b y K m β) :
    NoMismatch r b x z y K m c α β (fun i => index (σ (z i))) 8 := by
  intro j hj a ha l hl ht
  have ha' := ha.trans (light_sub ..)
  have hl' := hl.trans (light_sub ..)
  constructor
  · intro bad
    obtain ⟨g,hg,he⟩ := hβ.representatives hj.le (h.pos j)
    apply cut_row h ha' hl' ht (hα.thin hj ha) (hα.det_tag a _)
    have hs := (card_le_card (image_mono g hl)).trans hg
    have hinfo := info_by_hint (col_hint hs a) (left_count h ha hl hα hj g he bad)
      (h.pos j) (by decide)
    norm_num only [Nat.cast_ofNat] at hinfo
    exact hinfo
  · intro bad
    obtain ⟨g,hg,he⟩ := hα.representatives hj.le (h.pos j)
    apply cut_col h ha' hl' ht (hβ.thin hj hl) (hβ.det_tag l _)
    have hs := (card_le_card (image_mono g ha)).trans hg
    have hinfo := info_by_hint (row_hint hs l) (right_count h ha hl hβ hj g he bad)
      (h.pos j) (by decide)
    norm_num only [Nat.cast_ofNat] at hinfo
    exact hinfo

def offsets : Finset ℤ := Icc (-2) 2

def around (R V : Finset ℂ) : Finset ℤ :=
  ((((R ×ˢ R) ×ˢ (V ×ˢ V)) ×ˢ offsets).image fun p =>
    index ((p.1.1.1 - p.1.1.2) / (p.1.2.1 - p.1.2.2)) + p.2)

lemma around_size (R V : Finset ℂ) :
    (around R V).card ≤ R.card^2 * V.card^2 * 5 := by
  apply le_trans card_image_le
  simp only [card_product,sq,show offsets.card = 5 by decide,le_refl]

lemma scale_close {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) (h : ‖z‖ ≤ 2 * ‖w‖) :
    index w ≤ index z + 2 := by
  by_contra! he
  have hgap := scale_gap (show -index w + 2 ≤ -index z by omega)
  change radAt (index w) ≤ radAt (index z) / 4 at hgap
  linarith [(index_range hz).1,(index_range hw).2]

lemma around_mem {R V : Finset ℂ} {z t t' u u' : ℂ} (hz : z ≠ 0)
    (ht : t ∈ R) (ht' : t' ∈ R) (hu : u ∈ V) (hu' : u' ∈ V)
    (h : closeRatio z (t-t') (u'-u)) : index z ∈ around R V := by
  let w := (t-t')/(u'-u)
  have hw : w ≠ 0 := div_ne_zero h.1 h.2.1
  have hr : 1/2 ≤ ‖z/w‖ ∧ ‖z/w‖ ≤ 2 := h.2.2
  rw [norm_div] at hr
  have h1 := scale_close hz hw ((div_le_iff₀ (norm_pos_iff.mpr hw)).mp hr.2)
  have h2 : index z ≤ index w + 2 := scale_close hw hz
    (by linarith [(le_div_iff₀ (norm_pos_iff.mpr hw)).mp hr.1])
  exact mem_image.mpr ⟨(((t,t'),(u',u)),index z-index w),
    mem_product.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨ht,ht'⟩,mem_product.mpr ⟨hu',hu⟩⟩,
      mem_Icc.mpr (by omega)⟩,show index w+(index z-index w)=index z by omega⟩

def missed (α : I → ℕ → ℤ) (σ : F →+* ℂ) (z : I → F) (R V : Finset ℂ) (i : I) :=
  α i 1 + 32 ≤ α i 3 ∧ index (σ (z i)) ∉ around R V

lemma count_missed {R V : Finset ℂ} (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m))
    (hα : Chart σ r (T x z) K m α) (hm : 1 ≤ m)
    (g : I → ℂ) (f' : J → ℂ)
    (hu : ∀ i ∈ a, g i ∈ R ∧ ‖σ (T x z i)-g i‖ ≤ 4*radAt (α i 3))
    (hw : ∀ k ∈ l, f' k ∈ V ∧ ‖σ (y k)-f' k‖ ≤ 4*radAt (β k 4))
    (hk : ∀ i ∈ a, ∀ k ∈ l, α i 3 ≤ β k 4 + index (σ (z i))+8)
    (hbad : ∀ i ∈ a, missed α σ z R V i) :
    ∀ w ∈ a ×ˢ l, ((blocks (a ×ˢ l) (addObs x z y) w).image
      (row (tag σ (T x z) α 1))).card ≤ 8 := by
  intro w _
  let C := blocks (a ×ˢ l) (addObs x z y) w
  have sub : ∀ i ∈ C, i.1 ∈ a ∧ i.2 ∈ l := fun _ hi => mem_product.mp (cell_iff.mp hi).1
  have same : ∀ i ∈ C, z i.1 = z w.1 := fun _ hi => (Prod.mk.inj (cell_iff.mp hi).2).2
  have nz : ∀ i ∈ C, σ (z i.1) ≠ 0 := fun _ hi =>
    (map_ne_zero σ).mpr (h.nz _ (light_sub _ _ _ (ha (sub _ hi).1)))
  apply exceptional_eight (s := r) (f := fun i => σ (T x z i)) (cap := r.card/K 1)
    C (fun i => σ (T x z i.1)) (fun i => σ (y i.2)) (fun i => g i.1)
    (fun i => f' i.2) (σ (x w.1 + y w.2)) (σ (z w.1))
    (fun i => -(α i.1 1)) (fun i => radAt (α i.1 3))
  · intro i hi
    have he : x i.1 + y i.2 = x w.1 + y w.2 := (Prod.mk.inj (cell_iff.mp hi).2).1
    rw [← same i hi,← he]
    exact mul_id σ x z y i.1 i.2
  · exact fun i hi => hα.scale_at _ hm _ (ha (sub i hi).1)
  · intro i hi
    have hh := (hbad i.1 (sub i hi).1).1
    have ht := rad_anti (show α i.1 1 ≤ α i.1 3 - (32:ℕ) by omega)
    rw [rad_times] at ht
    exact ht
  · exact fun i hi => (hu _ (sub i hi).1).2
  · intro i hi
    rw [← same i hi]
    exact representative_error (hw _ (sub i hi).2).2 (radius_wide (nz i hi)
      (hk _ (sub i hi).1 _ (sub i hi).2))
  · intro i hi k hk'
    rw [← same i hi]
    exact fun u => (hbad _ (sub i hi).1).2 (around_mem (nz i hi)
      (hu _ (sub i hi).1).1 (hu _ (sub k hk').1).1
      (hw _ (sub i hi).2).1 (hw _ (sub k hk').2).1 u)

def archCap (K : ℕ → ℕ) := K 3 ^ 2 * K 4 ^ 2 * 5 + 49

lemma covering {R V : Finset ℂ} {D : ℕ → ℤ} (hm : 4 ≤ m)
    (hα : Chart σ r (T x z) K m α)
    (hR : R.card ≤ K 3) (hV : V.card ≤ K 4)
    (hfit : ∀ i ∈ a, Aligned α D (fun i => index (σ (z i))) 8 m i)
    (hn : ∀ i ∈ a, ¬ missed α σ z R V i) :
    ∃ L : F → Finset ℤ, (∀ t, (L t).card ≤ archCap K) ∧
      ∀ i ∈ a, index (σ (z i)) ∈ L (T x z i) := by
  have h : ∀ t : F, ∃ S : Finset ℤ, S.card ≤ archCap K ∧
      ∀ i ∈ a, T x z i = t → index (σ (z i)) ∈ S := by
    intro t
    by_cases he : ∃ i ∈ a, T x z i = t
    · obtain ⟨i,hi,rfl⟩ := he
      let B := Icc (α i 1 - D 2 - 8) (α i 1 - D 2 + 40)
      refine ⟨around R V ∪ B,(card_union_le _ _).trans (Nat.add_le_add ?_ ?_),?_⟩
      · exact (around_size R V).trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.pow_le_pow_left hR 2) (Nat.pow_le_pow_left hV 2)))
      · unfold B
        rw [Int.card_Icc]
        omega
      intro u hu hT
      have h1 : α u 1 ≤ D 2 + index (σ (z u)) + 8 := (hfit u hu 1 (by omega)).2
      have h2 : D 2 + index (σ (z u)) ≤ α u 3 + 8 := (hfit u hu 2 (by omega)).1
      apply mem_union.mpr
      by_cases hb : α u 1 + 32 ≤ α u 3
      · exact Or.inl (by by_contra ha; exact hn u hu ⟨hb,ha⟩)
      right
      apply mem_Icc.mpr
      rw [← hα.same u i hT]
      omega
    · exact ⟨∅,by simp,fun i hi he' => (he ⟨i,hi,he'⟩).elim⟩
  choose L hl using h
  exact ⟨L,fun t => (hl t).1,fun i hi => (hl _).2 i hi rfl⟩

/-- Away from a uniformly small exceptional set the dyadic exponent
of a multiplier takes boundedly many values over each product. -/
theorem arch_lists (σ : F →+* ℂ) (h : Context r b x z y e c K m)
    (hm : 4 ≤ m) (h2 : 2 ≤ K 0) :
    ∃ A ⊆ r, ((r \ A).card:ℝ) ≤ (8*m+5)*c*r.card ∧
    ∃ L : F → Finset ℤ, (∀ t, (L t).card ≤ archCap K) ∧
      ∀ i ∈ A, index (σ (z i)) ∈ L (T x z i) := by
  obtain ⟨α,hα⟩ := make_chart σ h.nr (T x z) h.inc h2 m
  obtain ⟨β,hβ⟩ := make_chart σ h.ns y h.inc h2 m
  obtain ⟨D,G,hG,hsize,hfit,hY⟩ := align h (no_mismatch h hα hβ)
  let P := light r (T x z) (K m)
  let Q := light b y (K m)
  let l := Q.filter (fun k => D 4 ≤ β k 4)
  obtain ⟨g,hg,hu⟩ := hα.representatives (show 3 ≤ m by omega) (h.pos 3)
  obtain ⟨f,hf,hw⟩ := hβ.representatives hm (h.pos 4)
  let R := P.image g
  let V := Q.image f
  have hl : l ⊆ b := (filter_subset _ _).trans (light_sub ..)
  have hleft : G ⊆ r := hG.trans (light_sub ..)
  have move : ∀ a ⊆ G, (∀ i ∈ a, missed α σ z R V i) →
      Big (r ×ˢ b) (a ×ˢ l) c → False := by
    intro a ha hbad hb
    have ha' := ha.trans hG
    have hm' : 1 ≤ m := by omega
    apply cut_row h (ha.trans hleft) hl hb (j := 0) (hα.thin hm' ha') (hα.det_tag a _)
    apply info_of_list
    intro w hmem
    have low : (8:ℝ) ≤ 16*(K 0:ℝ) := by
      have hbase : (1:ℝ) ≤ K 0 := by exact_mod_cast h.base
      linarith
    apply le_trans _ low
    have hw' := count_missed (β := β) (l := l) h ha' hα hm' g f
      (fun i hi => ⟨mem_image_of_mem _ (ha' hi),hu i (ha' hi)⟩)
      (fun k hk => ⟨mem_image_of_mem _ (mem_filter.mp hk).1,hw k (mem_filter.mp hk).1⟩)
      (fun i hi k hk => by
        have hh : α i 3 ≤ D 4 + index (σ (z i)) + 8 := (hfit _ (ha hi) 3 (by omega)).2
        have hy : D 4 ≤ β k 4 := (mem_filter.mp hk).2
        omega) hbad w hmem
    exact_mod_cast hw'
  obtain ⟨A,hA,hloss,hn⟩ := remove_small h hsize (missed α σ z R V) (hY 4) move
  exact ⟨A,hA.trans hleft,hloss,covering hm hα hg hf (fun i hi => hfit i (hA hi)) hn⟩

end
end InfiniteScales
