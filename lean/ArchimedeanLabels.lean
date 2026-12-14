/-
  Local geometry used at the real and complex places.
  Closed Euclidean balls carry the multiplicities of the finite sample.
  The real case is included by restricting the input to the real line.
-/
import Mathlib
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2500000
namespace ArchimedeanLabels
noncomputable section
open Classical Finset
variable {Ω A : Type}

def ball (s : Finset Ω) (f : Ω → ℂ) (z : ℂ) (r : ℝ) : Finset Ω :=
  s.filter (fun i => ‖f i - z‖ ≤ r)

def First (s : Finset Ω) (f : Ω → ℂ) (cap : ℕ) (z : ℂ) (r : ℝ) : Prop :=
  0 < r ∧ (ball s f z r).card ≤ cap ∧ cap < (ball s f z (2*r)).card

variable {s : Finset Ω} {f : Ω → ℂ} {cap : ℕ}
    {x t t' z y y' : ℂ} {r r' : ℝ}

lemma tri (x y z : ℂ) : ‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

lemma First.incompatible (h : First s f cap t r) (k : First s f cap t' r')
    (hc : ‖t-t'‖ ≤ r/4) : r/4 < r' := by
  by_contra! lo
  have sub : ball s f t' (2*r') ⊆ ball s f t r := by
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have u := tri (f i) t' t
    rw [norm_sub_rev t' t] at u
    exact mem_filter.mpr ⟨hi,by linarith [h.1]⟩
  exact (not_lt.mpr ((card_le_card sub).trans h.2.1)) k.2.2

def scale (j : ℤ) : ℝ := (2 : ℝ)^j

lemma scale_pos (j : ℤ) : 0 < scale j := by unfold scale; positivity

lemma scale_gap {i j : ℤ} (h : i+2 ≤ j) : scale i ≤ scale j / 4 := by
  have e : (2:ℝ)^(i+2) ≤ (2:ℝ)^j :=
    zpow_le_zpow_right₀ (by norm_num) h
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_ofNat] at e
  unfold scale
  linarith

lemma First.near_scale {i j : ℤ} (hi : First s f cap t (scale i))
    (hj : First s f cap t' (scale j))
    (ht : ‖t-x‖ ≤ scale i / 8) (ht' : ‖t'-x‖ ≤ scale j / 8) :
    i ≤ j+1 := by
  by_contra! e
  have q := scale_gap (show j+2 ≤ i by omega)
  have u := tri t x t'
  rw [norm_sub_rev x t'] at u
  exact (not_lt.mpr q) (hi.incompatible hj (by linarith [hi.1]))

def coord (r a : ℝ) : ℤ := ⌊4*a/r⌋

def label (j : ℤ) (t : ℂ) : ℤ × ℤ × ℤ :=
  (j,coord (scale j) t.re,coord (scale j) t.im)

def pairList (r a : ℝ) : Finset ℤ := {⌊4*a/r-1/2⌋,⌊4*a/r-1/2⌋+1}

lemma pairList_two (r a : ℝ) : (pairList r a).card ≤ 2 :=
  by simp [pairList]

lemma coord_mem {a b : ℝ} (hr : 0 < r) (h : |a-b| ≤ r/8) :
    coord r a ∈ pairList r b := by
  obtain ⟨l,u⟩ := abs_le.mp h
  have lo : 4*b/r-1/2 ≤ 4*a/r := by field_simp;linarith
  have hi : 4*a/r ≤ 4*b/r-1/2+1 := by field_simp;linarith
  have k := Int.floor_mono hi
  rw [Int.floor_add_one] at k
  have m := Int.floor_mono lo
  simp only [coord,pairList,mem_insert,mem_singleton]
  omega

lemma coord_close {a b : ℝ} (hr : 0 < r) (h : coord r a = coord r b) :
    |a-b| ≤ r/4 := by
  unfold coord at h
  have ha := Int.floor_le (4*a/r)
  have hb := Int.lt_floor_add_one (4*a/r)
  rw [h] at ha hb
  have k := Int.floor_le (4*b/r)
  have l := Int.lt_floor_add_one (4*b/r)
  have p : 4*a/r ≤ 4*b/r + 1 := by linarith
  have q : 4*b/r ≤ 4*a/r + 1 := by linarith
  field_simp at p q
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma label_thin (j : ℤ) (h : First s f cap t (scale j)) :
    (s.filter (fun i => label j (f i) = label j t)).card ≤ cap := by
  refine le_trans (card_le_card ?_) h.2.1
  intro i hi
  obtain ⟨hi,eq⟩ := mem_filter.mp hi
  have m := Prod.mk.inj (Prod.mk.inj eq).2
  have q := Complex.norm_le_abs_re_add_abs_im (f i-t)
  rw [Complex.sub_re,Complex.sub_im] at q
  exact mem_filter.mpr ⟨hi,by linarith [coord_close h.1 m.1,coord_close h.1 m.2,h.1]⟩

def options (j : ℤ) (x : ℂ) : Finset (ℤ × ℤ × ℤ) :=
  {j} ×ˢ (pairList (scale j) x.re ×ˢ pairList (scale j) x.im)

lemma options_four (j : ℤ) (x : ℂ) : (options j x).card ≤ 4 := by
  rw [options,card_product,card_product,card_singleton,one_mul]
  exact Nat.mul_le_mul (pairList_two ..) (pairList_two ..)

lemma mem_options {j : ℤ} (h : ‖t-x‖ ≤ scale j / 8) :
    label j t ∈ options j x := by
  have u := (Complex.abs_re_le_norm (t-x)).trans h
  have v := (Complex.abs_im_le_norm (t-x)).trans h
  rw [Complex.sub_re] at u
  rw [Complex.sub_im] at v
  exact mem_product.mpr ⟨mem_singleton.mpr rfl,mem_product.mpr
    ⟨coord_mem (scale_pos _) u,coord_mem (scale_pos _) v⟩⟩

theorem eight_labels (candidates : Finset A) (point : A → ℂ) (j : A → ℤ)
    (h : ∀ i ∈ candidates, First s f cap (point i) (scale (j i)))
    (ha : ∀ i ∈ candidates, ‖point i-x‖ ≤ scale (j i) / 8) :
    (candidates.image (fun i => label (j i) (point i))).card ≤ 8 := by
  rcases eq_empty_or_nonempty candidates with e|hne
  · simp [e]
  obtain ⟨i,hi,m⟩ := candidates.exists_min_image j hne
  refine le_trans (card_le_card (t:=options (j i) x ∪ options (j i+1) x) ?_) ?_
  · intro a he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    have lo := m u hu
    have up := (h _ hu).near_scale (h _ hi) (ha _ hu) (ha _ hi)
    have k := mem_options (ha _ hu)
    have : j u = j i ∨ j u = j i+1 := by omega
    rcases this with e|e
    · exact mem_union_left _ (by rw [e] at k ⊢;exact k)
    · exact mem_union_right _ (by rw [e] at k ⊢;exact k)
  · exact (card_union_le ..).trans (Nat.add_le_add (options_four ..) (options_four ..))

/-- Greedy parent cover, always taking a smallest remaining radius.
    An intersection is needed only on the finite sample. -/
theorem parent_selection (candidates : Finset A) (point : A → ℂ) (r : A → ℝ)
    (h : ∀ i ∈ candidates, First s f cap (point i) (r i)) :
    ∃ reps ⊆ candidates,
      (cap+1)*reps.card ≤ (reps.biUnion (fun i => ball s f (point i) (2*r i))).card ∧
      ∀ j ∈ candidates, ∃ i ∈ reps, ‖point j-point i‖ ≤ 4*r j := by
  let b := fun i => ball s f (point i) (2*r i)
  induction candidates using Finset.strongInductionOn with
  | _ c ih =>
    rcases eq_empty_or_nonempty c with hh|hn
    · exact ⟨∅,empty_subset _,by simp,by simp [hh]⟩
    obtain ⟨i,hi,m⟩ := c.exists_min_image r hn
    let rest := c.filter (fun j => Disjoint (b i) (b j))
    have a : cap+1 ≤ (b i).card := (h i hi).2.2
    have n : i ∉ rest := by
      intro k
      have e := disjoint_self.mp (mem_filter.mp k).2
      rw [show b i = ∅ from e,card_empty] at a
      omega
    have sub : rest ⊂ c := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset ..,?_⟩
      intro he
      exact n (he.symm ▸ hi)
    obtain ⟨reps,hs,hc,hcov⟩ := ih rest sub (fun j hj => h _ (sub.1 hj))
    refine ⟨insert i reps,insert_subset hi (hs.trans sub.1),?_,?_⟩
    · have di : Disjoint (b i) (reps.biUnion b) := by
        rw [disjoint_left]
        intro j hj hk
        obtain ⟨v,hv,hk⟩ := mem_biUnion.mp hk
        exact disjoint_left.mp (mem_filter.mp (hs hv)).2 hj hk
      change (cap+1)*(insert i reps).card ≤ ((insert i reps).biUnion b).card
      rw [biUnion_insert,card_union_of_disjoint di,card_insert_of_notMem (fun e => n (hs e))]
      change (cap+1)*reps.card ≤ (reps.biUnion b).card at hc
      rw [Nat.mul_add,Nat.mul_one,add_comm]
      exact Nat.add_le_add a hc
    · intro j hj
      by_cases q : Disjoint (b i) (b j)
      · obtain ⟨v,hv,d⟩ := hcov _ (mem_filter.mpr ⟨hj,q⟩)
        exact ⟨v,mem_insert_of_mem hv,d⟩
      obtain ⟨u,hu,hv⟩ := not_disjoint_iff.mp q
      have x : ‖f u - point i‖ ≤ 2*r i := (mem_filter.mp hu).2
      have y : ‖f u - point j‖ ≤ 2*r j := (mem_filter.mp hv).2
      have z := tri (point j) (f u) (point i)
      rw [norm_sub_rev (point j) (f u)] at z
      exact ⟨i,mem_insert_self ..,by linarith [m j hj]⟩

theorem parent_cover (candidates : Finset A) (point : A → ℂ) (r : A → ℝ)
    (h : ∀ i ∈ candidates, First s f cap (point i) (r i)) :
    ∃ reps ⊆ candidates, (cap+1)*reps.card ≤ s.card ∧
      ∀ j ∈ candidates, ∃ i ∈ reps, ‖point j-point i‖ ≤ 4*r j := by
  obtain ⟨reps,hs,hc,hcov⟩ := parent_selection _ _ _ h
  refine ⟨reps,hs,hc.trans (card_le_card ?_),hcov⟩
  intro v hv
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
  exact (mem_filter.mp hi).1

theorem first_exists (hc : cap < s.card)
    (hl : (s.filter (fun i => f i = t)).card ≤ cap) :
    ∃ j : ℤ, First s f cap t (scale j) := by
  let pool := s.filter (fun i => f i ≠ t)
  have sub : pool ⊆ s := filter_subset ..
  have ne : pool.Nonempty := by
    by_contra h
    have bad : s ⊆ s.filter (fun i => f i = t) := by
      intro i hi
      exact mem_filter.mpr ⟨hi,Classical.by_contradiction fun k =>
        h ⟨i,mem_filter.mpr ⟨hi,k⟩⟩⟩
    exact (not_lt.mpr ((card_le_card bad).trans hl)) hc
  have pos (i) (h : i ∈ pool) : 0 < ‖f i-t‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (mem_filter.mp h).2)
  obtain ⟨a,ha,ma⟩ := pool.exists_min_image (fun i => ‖f i-t‖) ne
  obtain ⟨b,hb,mb⟩ := pool.exists_max_image (fun i => ‖f i-t‖) ne
  obtain ⟨u,hu,_⟩ := exists_mem_Ioc_zpow (pos _ ha) (by norm_num : (1:ℝ) < 2)
  obtain ⟨v,_,hv⟩ := exists_mem_Ioc_zpow (pos _ hb) (by norm_num : (1:ℝ) < 2)
  let P : ℤ → Prop := fun j => (ball s f t (scale j)).card ≤ cap
  have pu : P u := by
    refine le_trans (card_le_card ?_) hl
    intro i hi
    obtain ⟨hi,hx⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi,?_⟩
    by_contra hne
    exact (not_lt.mpr ((ma i (mem_filter.mpr ⟨hi,hne⟩)).trans hx)) hu
  have bound (z : ℤ) (hz : P z) : z ≤ v := by
    by_contra! h
    have hpow : (2:ℝ)^(v+1) ≤ scale z :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have cover : s ⊆ ball s f t (scale z) := by
      intro i hi
      refine mem_filter.mpr ⟨hi,?_⟩
      by_cases e : f i = t
      · simpa [e] using (scale_pos z).le
      exact (mb _ (mem_filter.mpr ⟨hi,e⟩)).trans (hv.trans hpow)
    exact (not_lt.mpr ((card_le_card cover).trans hz)) hc
  obtain ⟨j,hj,q⟩ := Int.exists_greatest_of_bdd (P:=P) ⟨v,bound⟩ ⟨u,pu⟩
  refine ⟨j,scale_pos _,hj,?_⟩
  by_contra! hn
  have e : scale (j+1) = 2*scale j := by
    unfold scale
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm]
  have h : P (j+1) := by unfold P;rw [e];exact hn
  have := q _ h
  omega

theorem product_estimate {S y₀ : ℂ} {a b : ℝ}
    (ht : t = z*(S-y)) (hy : ‖y-y₀‖ ≤ 4*b) (h : ‖z‖*b ≤ a/32) :
    ‖t-z*(S-y₀)‖ ≤ a/8 := by
  rw [ht,show z*(S-y)-z*(S-y₀) = z*(y₀-y) by ring,norm_mul,norm_sub_rev y₀ y]
  linarith [mul_le_mul_of_nonneg_left hy (norm_nonneg z)]

theorem summand_estimate {S t₀ : ℂ} {a b : ℝ}
    (hy : y = S-t/z) (ht : ‖t-t₀‖ ≤ 4*a) (hz : z ≠ 0)
    (h : 32*a ≤ ‖z‖*b) :
    ‖y-(S-t₀/z)‖ ≤ b/8 := by
  rw [hy,show (S-t/z)-(S-t₀/z) = (t₀-t)/z by ring,norm_div,norm_sub_rev t₀ t]
  exact (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr (by linarith)

def closeRatio (z a b : ℂ) : Prop :=
  a ≠ 0 ∧ b ≠ 0 ∧ 1/2 ≤ ‖z / (a/b)‖ ∧ ‖z / (a/b)‖ ≤ 2

theorem close_of_errors {a b d : ℂ} (hd : 0 < ‖d‖)
    (ha : ‖d-a‖ ≤ ‖d‖/4) (hb : ‖d-z*b‖ ≤ ‖d‖/4) :
    closeRatio z a b := by
  have h0 := abs_le.mp ((abs_norm_sub_norm_le d a).trans ha)
  have h1 := abs_le.mp ((abs_norm_sub_norm_le d (z*b)).trans hb)
  have na : 0 < ‖a‖ := by linarith
  have nb : z*b ≠ 0 := norm_pos_iff.mp (by linarith)
  refine ⟨norm_pos_iff.mp na,right_ne_zero_of_mul nb,?_⟩
  rw [div_div_eq_mul_div,norm_div]
  exact ⟨(le_div_iff₀ na).mpr (by linarith),(div_le_iff₀ na).mpr (by linarith)⟩

lemma diff_error {a b a₀ b₀ : ℂ} {c : ℝ}
    (ha : ‖a-a₀‖ ≤ c) (hb : ‖b-b₀‖ ≤ c) :
    ‖(a-b)-(a₀-b₀)‖ ≤ 2*c := by
  rw [show (a-b)-(a₀-b₀) = (a-a₀)-(b-b₀) by ring]
  linarith [norm_sub_le_of_le ha hb]

/-- Error bounds are measured in the scale of t, for both differences.
    They are deliberately rounded up to include dyadic endpoints. -/
theorem far_forces_ratio {t₀ t₀' y₀ y₀' : ℂ} {r₁ r₃ : ℝ}
    (hpos : 0 < r₁) (hgap : (2:ℝ)^32*r₃ ≤ r₁)
    (hrel : t-t' = z*(y'-y))
    (ht : ‖t-t₀‖ ≤ 4*r₃) (ht' : ‖t'-t₀'‖ ≤ 4*r₃)
    (hy : ‖z*y-z*y₀‖ ≤ 2048*r₃) (hy' : ‖z*y'-z*y₀'‖ ≤ 2048*r₃)
    (hfar : r₁/16 ≤ ‖t-t'‖) :
    closeRatio z (t₀-t₀') (y₀'-y₀) := by
  have hd : 0 < ‖t-t'‖ := by linarith
  apply close_of_errors hd
  · linarith [diff_error ht ht']
  · rw [hrel,mul_sub,mul_sub]
    rw [mul_sub] at hrel
    have e := diff_error hy' hy
    rw [hrel] at hfar
    linarith

lemma dyadic_half {i j : ℤ} (h : scale i/4 < scale j) : scale i/2 ≤ scale j := by
  have hj : i ≤ j+1 := by
    by_contra! k
    exact (not_lt.mpr (scale_gap (show j+2 ≤ i by omega))) h
  have he : scale i ≤ (2:ℝ)^(j+1) := zpow_le_zpow_right₀ (by norm_num) hj
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one] at he
  unfold scale at he ⊢
  linarith

lemma representative_error {y₀ : ℂ} {r₃ r₄ : ℝ}
    (hy : ‖y-y₀‖ ≤ 4*r₄) (h : ‖z‖*r₄ ≤ 512*r₃) :
    ‖z*y-z*y₀‖ ≤ 2048*r₃ := by
  rw [← mul_sub,norm_mul]
  linarith [mul_le_mul_of_nonneg_left hy (norm_nonneg z)]

/-- A candidate is a pair (product,summand) with the same observed sum
    and multiplier as the other candidates. The two representatives may
    be chosen separately. Excluding every ratio of their differences leaves
    only eight labels at the first threshold. -/
theorem exceptional_eight (c : Finset A) (T Y T₀ Y₀ : A → ℂ) (S z : ℂ)
    (j : A → ℤ) (r₃ : A → ℝ)
    (hr : ∀ i ∈ c, T i = z*(S-Y i))
    (hf : ∀ i ∈ c, First s f cap (T i) (scale (j i)))
    (hg : ∀ i ∈ c, (2:ℝ)^32*r₃ i ≤ scale (j i))
    (ht : ∀ i ∈ c, ‖T i-T₀ i‖ ≤ 4*r₃ i)
    (hy : ∀ i ∈ c, ‖z*Y i-z*Y₀ i‖ ≤ 2048*r₃ i)
    (hn : ∀ i ∈ c, ∀ k ∈ c, ¬closeRatio z (T₀ i-T₀ k) (Y₀ k-Y₀ i)) :
    (c.image (fun i => label (j i) (T i))).card ≤ 8 := by
  rcases eq_empty_or_nonempty c with e|hne
  · simp [e]
  obtain ⟨i,hi,mi⟩ := c.exists_max_image r₃ hne
  refine eight_labels (x:=T i) _ _ _ hf ?_
  intro k hk
  have rel : T i-T k = z*(Y k-Y i) := by rw [hr i hi,hr k hk]; ring
  have near : ‖T i-T k‖ < scale (j i)/16 := by
    by_contra! w
    exact hn _ hi _ hk (far_forces_ratio (scale_pos _) (hg _ hi) rel (ht _ hi)
      (by linarith [ht k hk,mi k hk]) (hy _ hi) (by linarith [hy k hk,mi k hk]) w)
  have size := dyadic_half ((hf i hi).incompatible (hf k hk) (by linarith [scale_pos (j i)]))
  rw [norm_sub_rev]
  linarith

end
end ArchimedeanLabels
