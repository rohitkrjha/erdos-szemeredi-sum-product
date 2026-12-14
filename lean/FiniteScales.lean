import ComparisonEngine
import LocalSumProduct
import MultiplierLists

/- Local residue lists at a finite place. Repetitions in the observed products and sums are allowed. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace FiniteScales
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open RectanglePartitions ComparisonEngine LocalSumProduct
variable {I J F : Type} [Field F] {r a : Finset I} {b l : Finset J}
variable {x z : I → F} {y : J → F} {K : ℕ → ℕ} {m j n : ℕ} {e c : ℝ}
abbrev Val (F : Type) [Field F] := Valuation F (WithZero (Multiplicative ℤ))
variable {v : Val F}

def Chart (v : Val F) (r : Finset I) (f : I → F) (K : ℕ → ℕ) (m : ℕ)
    (α : I → ℕ → ℤ) :=
  ∀ j ≤ m, ∀ i ∈ light r f (K m), First v r f (f i) (r.card/K j) (α i j)

lemma make_chart (v : Val F) (hr : r.Nonempty) (f : I → F)
    (hK : StrictMono K) (h2 : 2 ≤ K 0) (m : ℕ) :
    ∃ α : I → ℕ → ℤ, Chart v r f K m α := by
  have h : ∀ i j, ∃ t : ℤ, j ≤ m → i ∈ light r f (K m) →
      First v r f (f i) (r.card/K j) t := by
    intro i j
    by_cases hh : j ≤ m ∧ i ∈ light r f (K m)
    · have hk : 1 < K j := h2.trans (hK.monotone (Nat.zero_le _))
      obtain ⟨t,ht⟩ := first_exists v r f (f i) (r.card/K j)
        (Nat.div_lt_self (card_pos.mpr hr) hk)
        (light_at (hK.monotone hh.1) hh.2 (by omega))
      exact ⟨t,fun _ _ => ht⟩
    · exact ⟨0,fun h1 h2 => (hh ⟨h1,h2⟩).elim⟩
  choose α ha using h
  exact ⟨α,fun j hj i hi => ha i j hj hi⟩

variable {α : I → ℕ → ℤ} {β : J → ℕ → ℤ} {f : I → F}

def tag (v : Val F) (r : Finset I) (f : I → F) (α : I → ℕ → ℤ) (j : ℕ) (i : I) :=
  atoms v r f (f i) (α i j)

lemma Chart.unique (h : Chart v r f K m α) (hj : j ≤ m)
    {i i' : I} (hi : i ∈ light r f (K m)) (hi' : i' ∈ light r f (K m))
    (he : f i = f i') : α i j = α i' j := by
  apply first_unique (h j hj i hi)
  rw [he]
  exact h j hj i' hi'

lemma Chart.det_tag (h : Chart v r f K m α) (hj : j ≤ m)
    (ha : a ⊆ light r f (K m)) : det a f (tag v r f α j) := by
  intro i hi i' hi' he
  unfold tag
  rw [h.unique hj (ha hi) (ha hi') he,he]

lemma Chart.thin (h : Chart v r f K m α) (hj : j ≤ m)
    (ha : a ⊆ light r f (K m)) : Thin r a (tag v r f α j) (K j) := by
  intro i hi
  apply le_trans _ (h j hj i (ha hi)).1
  apply card_le_card
  change blocks a (tag v r f α j) i ⊆ tag v r f α j i
  intro i' hi'
  obtain ⟨hi',e⟩ := cell_iff.mp hi'
  rw [← e]
  apply mem_filter.mpr
  exact ⟨light_sub _ _ _ (ha hi'),by simp [Near]⟩

lemma Chart.representatives (h : Chart v r f K m α) (hj : j ≤ m)
    (hk : 0 < K j) :
    ∃ g : I → F, ((light r f (K m)).image g).card ≤ K j ∧
      ∀ i ∈ light r f (K m), Near v (α i j - 1) (g i) (f i) := by
  obtain ⟨R,hR,hh⟩ := parents_list (j := fun i => α i j) (h j hj)
  have hp : ∀ i, ∃ g : F, i ∈ light r f (K m) →
      g ∈ R ∧ Near v (α i j - 1) g (f i) := by
    intro i
    by_cases hi : i ∈ light r f (K m)
    · obtain ⟨g,hg,he⟩ := hh i hi
      exact ⟨g,fun _ => ⟨hg,he⟩⟩
    · exact ⟨0, fun h' => (hi h').elim⟩
  choose g hg using hp
  exact ⟨g,(card_le_card (image_subset_iff.mpr (fun i hi => (hg i hi).1))).trans
    (heavy_cap hk hR),fun i hi => (hg i hi).2⟩

lemma mul_id (x z : I → F) (y : J → F) (i : I) (k : J) :
    T x z i = z i * (x i + y k - y k) := by simp [T,mul_comm]

omit [Field F] in
lemma from_hint {f : Ω → B} {g : Ω → F}
    (hn : s.Nonempty) (hd : det s (pair p g) f) {k : ℕ} (hg : (s.image g).card ≤ k) :
    info s f p ≤ s.card * Real.log (16 * (k:ℝ)) := by
  apply sub_cost hd _ _ hn
  exact le_trans (Nat.cast_le.mpr hg)
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num))

lemma left_prediction (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m)) (hl : l ⊆ light b y (K m))
    (hα : Chart v r (T x z) K m α) (hj : j < m)
    (g : J → F) (hg : ∀ k ∈ light b y (K m), Near v (β k j - 1) (g k) (y k))
    (hbad : ∀ i ∈ a, ∀ k ∈ l, α i (j+1) + 0 < β k j + ord v (z i)) :
    det (a ×ˢ l) (pair (addObs x z y) (col g)) (row (tag v r (T x z) α (j+1))) := by
  intro i hi u hu he
  obtain ⟨hi1,hi2⟩ := mem_product.mp hi
  obtain ⟨hu1,hu2⟩ := mem_product.mp hu
  have hz : z i.1 = z u.1 := (Prod.mk.inj (Prod.mk.inj he).1).2
  have hs : x i.1 + y i.2 = x u.1 + y u.2 := (Prod.mk.inj (Prod.mk.inj he).1).1
  have ht : g i.2 = g u.2 := (Prod.mk.inj he).2
  have hi' := read_product (h.nz _ (light_sub _ _ _ (ha hi1))) (mul_id x z y i.1 i.2)
    (hg _ (hl hi2)) (i := α i.1 (j+1)) (by have := hbad _ hi1 _ hi2; omega)
  have hu' := read_product (h.nz _ (light_sub _ _ _ (ha hu1))) (mul_id x z y u.1 u.2)
    (hg _ (hl hu2)) (i := α u.1 (j+1)) (by have := hbad _ hu1 _ hu2; omega)
  rw [hz,hs,ht] at hi'
  exact (common_approximation (hα _ hj _ (ha hi1)) (hα _ hj _ (ha hu1)) hi' hu').2

lemma right_prediction (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m)) (hl : l ⊆ light b y (K m))
    (hβ : Chart v b y K m β) (hj : j < m)
    (g : I → F) (hg : ∀ i ∈ light r (T x z) (K m), Near v (α i j - 1) (g i) (T x z i))
    (hbad : ∀ i ∈ a, ∀ k ∈ l, β k (j+1) + ord v (z i) + 0 < α i j) :
    det (a ×ˢ l) (pair (addObs x z y) (row g)) (col (tag v b y β (j+1))) := by
  intro i hi u hu he
  obtain ⟨hi1,hi2⟩ := mem_product.mp hi
  obtain ⟨hu1,hu2⟩ := mem_product.mp hu
  have hz : z i.1 = z u.1 := (Prod.mk.inj (Prod.mk.inj he).1).2
  have hs : x i.1 + y i.2 = x u.1 + y u.2 := (Prod.mk.inj (Prod.mk.inj he).1).1
  have ht : g i.1 = g u.1 := (Prod.mk.inj he).2
  have hi' := read_summand (h.nz _ (light_sub _ _ _ (ha hi1))) (mul_id x z y i.1 i.2)
    (hg _ (ha hi1)) (j := β i.2 (j+1)) (by have := hbad _ hi1 _ hi2; omega)
  have hu' := read_summand (h.nz _ (light_sub _ _ _ (ha hu1))) (mul_id x z y u.1 u.2)
    (hg _ (ha hu1)) (j := β u.2 (j+1)) (by have := hbad _ hu1 _ hu2; omega)
  rw [hz,hs,ht] at hi'
  exact (common_approximation (hβ _ hj _ (hl hi2)) (hβ _ hj _ (hl hu2)) hi' hu').2

theorem no_mismatch (h : Context r b x z y e c K m)
    (hα : Chart v r (T x z) K m α) (hβ : Chart v b y K m β) :
    NoMismatch r b x z y K m c α β (fun i => ord v (z i)) 0 := by
  intro j hj a ha l hl ht
  have ha' := ha.trans (light_sub ..)
  have hl' := hl.trans (light_sub ..)
  have hn := ht.nonempty h.cp (h.nr.product h.ns)
  constructor
  · intro bad
    obtain ⟨g,hg,he⟩ := hβ.representatives hj.le (h.pos j)
    apply cut_row h ha' hl' ht (hα.thin hj ha) (hα.det_tag hj ha)
    have hsize := (card_le_card (image_mono g hl)).trans hg
    exact from_hint hn (left_prediction h ha hl hα hj g he bad) (col_hint hsize a)
  · intro bad
    obtain ⟨g,hg,he⟩ := hα.representatives hj.le (h.pos j)
    apply cut_col h ha' hl' ht (hβ.thin hj hl) (hβ.det_tag hj hl)
    have hsize := (card_le_card (image_mono g ha)).trans hg
    exact from_hint hn (right_prediction h ha hl hβ hj g he bad) (row_hint hsize l)

def misses (v : Val F) (R V : Finset F) (α : I → ℕ → ℤ) (z : I → F)
    (k : ℕ) (i : I) : Prop :=
  ∃ g : ℤ, 0 < g ∧ α i 1 + g ≤ α i k ∧ ∀ t ∈ centres R V, ¬ Rel v g (z i) t

lemma resolve_misses {R V : Finset F} {j : ℕ} (h : Context r b x z y e c K m)
    (ha : a ⊆ light r (T x z) (K m))
    (hα : Chart v r (T x z) K m α) (hm : 1 ≤ m)
    (hu : ∀ i ∈ a, ∃ t ∈ R, Near v (α i j-1) t (T x z i))
    (hw : ∀ k ∈ l, ∃ u ∈ V, Near v (β k m-1) u (y k))
    (hk : ∀ i ∈ a, ∀ k ∈ l, α i j ≤ β k m + ord v (z i))
    (hbad : ∀ i ∈ a, misses v R V α z j i) :
    det (a ×ˢ l) (addObs x z y) (row (tag v r (T x z) α 1)) := by
  intro i hi u he eq
  obtain ⟨hi1,hi2⟩ := mem_product.mp hi
  obtain ⟨hu1,hu2⟩ := mem_product.mp he
  obtain ⟨g,hg,hj,hmiss⟩ := hbad _ hi1
  obtain ⟨g',hg',hj',hmiss'⟩ := hbad _ hu1
  have hz : z i.1 = z u.1 := (Prod.mk.inj eq).2
  have hs : x i.1 + y i.2 = x u.1 + y u.2 := (Prod.mk.inj eq).1
  have ht := mul_id x z y i.1 i.2
  have hk' := hk _ hi1 _ hi2
  rw [hz,hs] at ht
  rw [hz] at hk' hmiss
  have hne := h.nz _ (light_sub _ _ _ (ha hu1))
  exact (unique_output hne ht (mul_id x z y u.1 u.2) (hα _ hm _ (ha hi1))
    (hα _ hm _ (ha hu1)) hg hg' hj hj' hk' (hk _ hu1 _ hu2)
    (hu _ hi1) (hu _ hu1) (hw _ hi2) (hw _ hu2) hmiss hmiss').2

lemma from_alignment {D : ℕ → ℤ} {i : I}
    (hi : Aligned α D (fun i => ord v (z i)) 0 m i) :
    MultiplierLists.Fits (α i) D (ord v (z i)) m := by
  intro j hj
  simpa only [add_zero] using hi j hj

def precisionList (v : Val F) (x z : I → F) (A : Finset I)
    (R : Finset F) (n : ℕ) : Prop :=
  ∀ i ∈ A, ∀ u ∈ A, ∀ w ∈ A, T x z u = T x z w →
    ∀ g : ℤ, 0 < g → g ≤ (n:ℤ) * (ord v (z w) - ord v (z u)) →
    ∃ t ∈ R, Rel v g (z i) t

lemma covering {G A : Finset I} {R V : Finset F} {D : ℕ → ℤ}
    (hα : Chart v r (T x z) K (2*n+4) α)
    (hg : G ⊆ light r (T x z) (K (2*n+4)))
    (hal : ∀ i ∈ G, Aligned α D (fun i => ord v (z i)) 0 (2*n+4) i)
    (hs : A ⊆ G) (hn : ∀ i ∈ A, ¬ misses v R V α z (2*n+3) i) :
    precisionList v x z A (centres R V) n := by
  intro i hi u hu w hw he g h0 hbound
  have ha : ∀ j ≤ 2*n+4, α u j = α w j :=
    fun j hj => hα.unique hj (hg (hs hu)) (hg (hs hw)) he
  have hu' := from_alignment (hal u (hs hu))
  have hw' := from_alignment (hal w (hs hw))
  have hw'' : MultiplierLists.Fits (α u) D (ord v (z w)) (2*n+4) := by
    intro j hj
    rw [ha (j+1) hj,ha j hj.le]
    exact hw' j hj
  have h1 := (MultiplierLists.global_precision n hu' hw''
    (from_alignment (hal i (hs hi)))).1
  by_contra! hmiss
  exact hn i hi ⟨g,h0,le_trans (add_le_add_right hbound _) h1,hmiss⟩

/-- Relative classes simultaneously covering all pairs left in a hard rectangle.
A single spread, even at a different product, supplies the depth in the list. -/
theorem finite_lists (v : Val F) (h : Context r b x z y e c K (2*n+4)) (h2 : 2 ≤ K 0) :
    ∃ A ⊆ r, ((r \ A).card:ℝ) ≤ (8*((2*n+4 : ℕ):ℝ)+5)*c*r.card ∧
    ∃ R : Finset F, (0:F) ∉ R ∧ R.card ≤ K (2*n+3)^2 * K (2*n+4)^2 ∧
    precisionList v x z A R n := by
  let m := 2*n+4
  let j := 2*n+3
  have hm : 1 ≤ m := by unfold m; omega
  have hj : j < m := by unfold j m; omega
  have hj' : j+1 = m := rfl
  obtain ⟨α,hα⟩ := make_chart v h.nr (T x z) h.inc h2 m
  obtain ⟨β,hβ⟩ := make_chart v h.ns y h.inc h2 m
  obtain ⟨D,G,hG,hsize,hfit,hY⟩ := align h (no_mismatch h hα hβ)
  let P := light r (T x z) (K m)
  let Q := light b y (K m)
  let l := Q.filter (fun k => D m ≤ β k m)
  obtain ⟨g,hg,hu⟩ := hα.representatives hj.le (h.pos j)
  obtain ⟨f,hf,hw⟩ := hβ.representatives le_rfl (h.pos m)
  let R := P.image g
  let V := Q.image f
  have hl : l ⊆ b := (filter_subset _ _).trans (light_sub ..)
  have hleft : G ⊆ r := hG.trans (light_sub ..)
  have move : ∀ a ⊆ G, (∀ i ∈ a, misses v R V α z j i) →
      Big (r ×ˢ b) (a ×ˢ l) c → False := by
    intro a ha hbad hb
    have ha' := ha.trans hG
    have read : det (a ×ˢ l) (addObs x z y) (row (tag v r (T x z) α 1)) := by
      apply resolve_misses h ha' hα hm (β := β) (j := j) _ _ _ hbad
      · intro i hi
        exact ⟨g i,mem_image_of_mem _ (ha' hi),hu i (ha' hi)⟩
      · intro k hk
        exact ⟨f k,mem_image_of_mem _ (mem_filter.mp hk).1,hw k (mem_filter.mp hk).1⟩
      · intro i hi k hk
        have hh : α i j ≤ D (j+1) + ord v (z i) + 0 := (hfit i (ha hi) j hj).2
        have hy : D m ≤ β k m := (mem_filter.mp hk).2
        rw [hj', add_zero] at hh
        exact hh.trans (add_le_add_left hy _)
    apply cut_row h (ha.trans hleft) hl hb (j := 0) (hα.thin hm ha') (hα.det_tag hm ha')
    rw [FiniteInformation.zero read]
    have hi : (1:ℝ) ≤ K 0 := by exact_mod_cast h.base
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by linarith))
  obtain ⟨A,hA,hloss,hn⟩ := remove_small h hsize (misses v R V α z j) (hY m) move
  refine ⟨A,hA.trans hleft,hloss,centres R V,?_,?_,covering hα hG hfit hA hn⟩
  · exact notMem_erase _ _
  · exact (card_centres R V).trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left hg 2) (Nat.pow_le_pow_left hf 2))

end
end FiniteScales
