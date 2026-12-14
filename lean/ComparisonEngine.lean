import RectanglePartitions
import SeparateHistories

/- Large rectangles compare adjacent local scales by conditioning on one median on the second side. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace ComparisonEngine
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open RectanglePartitions
variable {I J F : Type} [Field F] {r a : Finset I} {s' b : Finset J}
variable {x z : I → F} {y : J → F} {K : ℕ → ℕ} {m j : ℕ} {e c : ℝ}

def T (x z : I → F) (i : I) : F := x i * z i
def side (x : I → F) (v : I × J) : F := x v.1
def addObs (x z : I → F) (y : J → F) (v : I × J) : F × F := (x v.1 + y v.2,z v.1)
def mulObs (x z : I → F) (y : J → F) (v : I × J) : F × F := (T x z v.1,y v.2)

structure Context (r : Finset I) (s' : Finset J) (x z : I → F) (y : J → F)
    (e c : ℝ) (K : ℕ → ℕ) (m : ℕ) : Prop where
  nr : r.Nonempty
  ns : s'.Nonempty
  nz : ∀ i ∈ r, z i ≠ 0
  cp : 0 < c
  cs : c ≤ 1/4
  ep : 0 < e
  inc : StrictMono K
  base : 1 ≤ K 0
  gap : ∀ j, Gap e c (K j) (K (j+1))
  fixed : Hard (side (J := J) x) (addObs x z y) (mulObs x z y)
    e c (Real.log (K m)) (r ×ˢ s')

lemma Context.pos (h : Context r s' x z y e c K m) (i : ℕ) : 0 < K i :=
  h.base.trans (h.inc.monotone (Nat.zero_le i))

lemma Context.two (h : Context r s' x z y e c K m) : 1 < K 1 :=
  h.base.trans_lt (h.inc Nat.zero_lt_one)

def light (s : Finset Ω) (p : Ω → A) (k : ℕ) : Finset Ω :=
  s.filter fun i => (blocks s p i).card ≤ s.card/k

lemma light_sub (s : Finset Ω) (p : Ω → A) (k : ℕ) : light s p k ⊆ s := filter_subset _ _

lemma heavy_cap {k : ℕ} (hk : 0 < k) {n d : ℕ}
    (h : d * (n/k+1) ≤ n) : d ≤ k := by
  by_contra! hv
  have ht : n < (n/k+1) * k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
  rw [mul_comm] at ht
  exact (not_le.mpr ht) ((Nat.mul_le_mul_right _ hv.le).trans h)

lemma heavy_bound (s : Finset Ω) (p : Ω → A) {k : ℕ} (hk : 0 < k) :
    ((s \ light s p k).image p).card ≤ k := by
  let t := (s \ light s p k).image p
  have hsum : ∑ a ∈ s.image p, (cell s p a).card = s.card := by
    exact (card_eq_sum_card_fiberwise (f:=p) (s:=s) (t:=s.image p)
      (fun i hi => mem_image_of_mem p hi)).symm
  apply heavy_cap hk (n := s.card)
  calc
    _ = ∑ _a ∈ t, (s.card/k+1) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ a ∈ t, (cell s p a).card := by
      apply sum_le_sum
      intro a ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      have hx : ¬ (blocks s p i).card ≤ s.card/k :=
        fun h => hn (mem_filter.mpr ⟨hi,h⟩)
      exact Nat.succ_le_of_lt (not_le.mp hx)
    _ ≤ ∑ a ∈ s.image p, (cell s p a).card :=
      sum_le_sum_of_subset (image_mono p sdiff_subset)
    _ = _ := hsum

lemma light_at {k l : ℕ} (h : l ≤ k) (hi : i ∈ light s p k) (hl : 0 < l) :
    (s.filter (fun j => p j = p i)).card ≤ s.card/l :=
  (mem_filter.mp hi).2.trans (Nat.div_le_div_left h hl)

lemma easy_left (h : Context r s' x z y e c K m) (ha : a ⊆ r)
    (hsize : (a.image (T x z)).card ≤ K m) (hn : a.Nonempty) :
    Easy (side (J := J) x) (addObs x z y) (Real.log (K m)) (a ×ˢ s') := by
  let g := fun v : I × J => T x z v.1
  have h1 : ((a ×ˢ s').image g).card ≤ K m :=
    (card_le_card (show (a ×ˢ s').image g ⊆ a.image (T x z) by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem _ (mem_product.mp hi).1)).trans hsize
  have hd : det (a ×ˢ s') (pair (addObs x z y) g) (side x) := by
    intro i hi j _ eq
    have hz : z i.1 = z j.1 := (Prod.mk.inj (Prod.mk.inj eq).1).2
    have hv : x i.1 * z i.1 = x j.1 * z j.1 := (Prod.mk.inj eq).2
    rw [← hz] at hv
    exact mul_right_cancel₀ (h.nz _ (ha (mem_product.mp hi).1)) hv
  exact sub_cost hd (K m) (by exact_mod_cast h1) (hn.product h.ns)

lemma easy_right (h : Context r s' x z y e c K m)
    (hsize : (b.image y).card ≤ K m) (hn : b.Nonempty) :
    Easy (side (J := J) x) (addObs x z y) (Real.log (K m)) (r ×ˢ b) := by
  let g := fun v : I × J => y v.2
  have h1 : ((r ×ˢ b).image g).card ≤ K m :=
    (card_le_card (show (r ×ˢ b).image g ⊆ b.image y by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
      exact mem_image_of_mem _ (mem_product.mp hi).2)).trans hsize
  have hd : det (r ×ˢ b) (pair (addObs x z y) g) (side x) := by
    intro i _ j _ eq
    have hy : y i.2 = y j.2 := (Prod.mk.inj eq).2
    have hv : x i.1 + y i.2 = x j.1 + y j.2 := (Prod.mk.inj (Prod.mk.inj eq).1).1
    rw [← hy] at hv
    exact add_right_cancel hv
  exact sub_cost hd (K m) (by exact_mod_cast h1) (h.nr.product hn)

lemma Context.light_left (h : Context r s' x z y e c K m) :
    ((r \ light r (T x z) (K m)).card : ℝ) < c*r.card := by
  let a := r \ light r (T x z) (K m)
  by_contra! hh
  have hr : 0 < (r.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.nr)
  have hn : a.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos h.cp hr).trans_le hh))
  have hb : Big (r ×ˢ s') (a ×ˢ s') c := by
    unfold Big
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)
  exact h.fixed.no_easy (product_subset_product sdiff_subset (Subset.refl _))
    (box_product a s') hb (easy_left h sdiff_subset (heavy_bound _ _ (h.pos m)) hn)

lemma Context.light_right (h : Context r s' x z y e c K m) :
    ((s' \ light s' y (K m)).card : ℝ) < c*s'.card := by
  let b := s' \ light s' y (K m)
  by_contra! hh
  have hs : 0 < (s'.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr h.ns)
  have hn : b.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos h.cp hs).trans_le hh))
  have hb : Big (r ×ˢ s') (r ×ˢ b) c := by
    unfold Big
    rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
  exact h.fixed.no_easy (product_subset_product (Subset.refl _) sdiff_subset)
    (box_product r b) hb (easy_right h (heavy_bound _ _ (h.pos m)) hn)

lemma large_pair {P : Finset I} {Q : Finset J}
    (hp : 4*c*r.card ≤ (P.card : ℝ))
    (hq : (s'.card : ℝ) ≤ 4 * Q.card) (hc : 0 ≤ c) :
    Big (r ×ˢ s') (P ×ˢ Q) c := by
  unfold Big
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α := ℝ) Q.card),
    mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ c * r.card)]

lemma sum_complement {t s : Finset Ω} (h : t ⊆ s) :
    ((s \ t).card : ℝ) + t.card = s.card := by
  exact_mod_cast card_sdiff_add_card_eq_card h

lemma median_on {s t : Finset Ω} (f : Ω → ℤ)
    (hc : ((s \ t).card : ℝ) < c*s.card) (h : t ⊆ s) (hs : c ≤ 1/4) :
    ∃ m : ℤ, ((s.card : ℝ) ≤ 4 * (t.filter fun i => m ≤ f i).card) ∧
      ((s.card : ℝ) ≤ 4 * (t.filter fun i => f i ≤ m).card) := by
  obtain ⟨m,hu,hv⟩ := SeparateHistories.median t f
  have hm := sum_complement h
  have hlo : (s.card : ℝ) < 2 * t.card := by
    linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) s.card),
      Nat.cast_nonneg (α := ℝ) s.card]
  have h1 := card_filter_add_card_filter_not (s := t) (fun i => m < f i)
  have h2 := card_filter_add_card_filter_not (s := t) (fun i => f i < m)
  simp only [not_lt] at h1 h2
  refine ⟨m,hlo.le.trans ?_,hlo.le.trans ?_⟩
  · exact_mod_cast (show 2*t.card ≤ 4*(t.filter fun i => m ≤ f i).card by omega)
  · exact_mod_cast (show 2*t.card ≤ 4*(t.filter fun i => f i ≤ m).card by omega)

def Thin (s t : Finset Ω) (p : Ω → A) (k : ℕ) : Prop :=
  ∀ i ∈ t, (blocks t p i).card ≤ s.card/k

lemma Thin.subset {s t w : Finset Ω} {k : ℕ} (h : Thin s t p k) (hw : w ⊆ t) :
    Thin s w p k := by
  intro i hi
  exact (card_le_card (filter_subset_filter _ hw)).trans (h i (hw hi))

def row (f : I → A) (v : I × J) := f v.1
def col (f : J → B) (v : I × J) := f v.2

lemma row_fiber (a : Finset I) (b : Finset J) (f : I → A) (v : I × J) :
    blocks (a ×ˢ b) (row f) v = blocks a f v.1 ×ˢ b := by
  ext w
  simp only [blocks,cell_iff,mem_product,row]
  tauto

lemma col_fiber (a : Finset I) (b : Finset J) (f : J → B) (v : I × J) :
    blocks (a ×ˢ b) (col f) v = a ×ˢ blocks b f v.2 := by
  ext w
  simp only [blocks,cell_iff,mem_product,col]
  tauto

lemma thin_row {f : I → A} {k : ℕ} (ha : Thin r a f k) (hb : b ⊆ s') :
    ∀ v ∈ a ×ˢ b, co (a ×ˢ b) (row f) v * k ≤ ((r ×ˢ s').card : ℝ) := by
  intro v hv
  change ((blocks (a ×ˢ b) (row f) v).card:ℝ) * k ≤ _
  rw [row_fiber,card_product,card_product]
  have h : (blocks a f v.1).card * k ≤ r.card :=
    (Nat.mul_le_mul_right _ (ha _ (mem_product.mp hv).1)).trans (Nat.div_mul_le_self _ _)
  rw [Nat.cast_mul,mul_right_comm]
  exact_mod_cast Nat.mul_le_mul h (card_le_card hb)

lemma thin_col {f : J → B} {k : ℕ} (ha : a ⊆ r) (hb : Thin s' b f k) :
    ∀ v ∈ a ×ˢ b, co (a ×ˢ b) (col f) v * k ≤ ((r ×ˢ s').card : ℝ) := by
  intro v hv
  change ((blocks (a ×ˢ b) (col f) v).card:ℝ) * k ≤ _
  rw [col_fiber,card_product,card_product]
  have h : (blocks b f v.2).card * k ≤ s'.card :=
    (Nat.mul_le_mul_right _ (hb _ (mem_product.mp hv).2)).trans (Nat.div_mul_le_self _ _)
  rw [Nat.cast_mul,mul_assoc]
  exact_mod_cast Nat.mul_le_mul (card_le_card ha) h

lemma cut_row (h : Context r s' x z y e c K m)
    (ha : a ⊆ r) (hb : b ⊆ s') (ht : Big (r ×ˢ s') (a ×ˢ b) c)
    {f : I → A} (hf : Thin r a f (K (j+1))) (hd : det a (T x z) f)
    (hi : info (a ×ˢ b) (row f) (addObs x z y) ≤
      (a ×ˢ b).card * Real.log (16 * (K j : ℝ))) : False := by
  apply h.fixed.exclude (product_subset_product ha hb) (box_product a b) ht
    h.ep.le h.cp (h.pos (j+1)) (h.gap j) _ _ (thin_row hf hb) hi
  · exact fun _ _ _ _ _ => rfl
  · intro v hv w hw e
    exact hd _ (mem_product.mp hv).1 _ (mem_product.mp hw).1 (Prod.mk.inj e).1

lemma cut_col (h : Context r s' x z y e c K m)
    (ha : a ⊆ r) (hb : b ⊆ s') (ht : Big (r ×ˢ s') (a ×ˢ b) c)
    {f : J → B} (hf : Thin s' b f (K (j+1))) (hd : det b y f)
    (hi : info (a ×ˢ b) (col f) (addObs x z y) ≤
      (a ×ˢ b).card * Real.log (16 * (K j : ℝ))) : False := by
  apply h.fixed.exclude (product_subset_product ha hb) (box_product a b) ht
    h.ep.le h.cp (h.pos (j+1)) (h.gap j) _ _ (thin_col ha hf) hi
  · exact fun _ _ _ _ e => e.symm
  · intro v hv w hw e
    exact hd _ (mem_product.mp hv).2 _ (mem_product.mp hw).2 (Prod.mk.inj e).2

variable {α : I → ℕ → ℤ} {β : J → ℕ → ℤ} {d : I → ℤ} {slack : ℤ}

def NoMismatch (r : Finset I) (s' : Finset J) (x z : I → F) (y : J → F)
    (K : ℕ → ℕ) (m : ℕ) (c : ℝ) (α : I → ℕ → ℤ) (β : J → ℕ → ℤ)
    (d : I → ℤ) (slack : ℤ) : Prop :=
  ∀ j < m, ∀ a ⊆ light r (T x z) (K m), ∀ b ⊆ light s' y (K m),
    Big (r ×ˢ s') (a ×ˢ b) c →
    (¬ ∀ i ∈ a, ∀ k ∈ b, α i (j+1) + slack < β k j + d i) ∧
    (¬ ∀ i ∈ a, ∀ k ∈ b, β k (j+1) + d i + slack < α i j)

def Aligned (α : I → ℕ → ℤ) (B : ℕ → ℤ) (d : I → ℤ)
    (slack : ℤ) (m : ℕ) (i : I) : Prop :=
  ∀ j < m, B j + d i ≤ α i (j+1) + slack ∧ α i j ≤ B (j+1) + d i + slack

lemma mass_split {P Q : I → Prop} {D E : ℝ}
    (hp : mass r P ≤ D) (hq : mass r Q ≤ E) :
    mass r (fun i => P i ∨ Q i) ≤ D+E := by
  apply le_trans _ (add_le_add hp hq)
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : P i ∨ Q i
  · rw [bit_true (b := fun j => P j ∨ Q j) (i := i) h]
    rcases h with h|h
    · rw [bit_true h]; exact le_add_of_nonneg_right (bit_nonneg ..)
    · rw [bit_true h]; exact le_add_of_nonneg_left (bit_nonneg ..)
  · rw [bit_false (b := fun j => P j ∨ Q j) (i := i) h]
    exact add_nonneg (bit_nonneg ..) (bit_nonneg ..)

lemma all_but {A : ℝ} (s : Finset I) (P : ℕ → I → Prop) (m : ℕ)
    (h : ∀ j < m, mass s (P j) ≤ A) :
    mass s (fun i => ∃ j < m, P j i) ≤ m*A := by
  induction m with
  | zero => simp [mass_card]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    apply le_trans _ (mass_split (ih (fun j hj => h j (by omega))) (h m (by omega)))
    apply mass_mono
    rintro i _ ⟨j,hj,hp⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · exact .inl ⟨j,hj,hp⟩
    · exact .inr hp

theorem align (h : Context r s' x z y e c K m)
    (ht : NoMismatch r s' x z y K m c α β d slack) :
    ∃ (B : ℕ → ℤ) (G : Finset I), G ⊆ light r (T x z) (K m) ∧
      ((r \ G).card : ℝ) ≤ (8*m+1)*c*r.card ∧
      (∀ i ∈ G, Aligned α B d slack m i) ∧
      (∀ j, (s'.card:ℝ) ≤ 4*((light s' y (K m)).filter fun k => B j ≤ β k j).card) := by
  let P := light r (T x z) (K m)
  let Q := light s' y (K m)
  choose B hB using fun j => median_on (fun k => β k j) h.light_right
    (light_sub ..) h.cs
  let low := fun j i => α i (j+1) + slack < B j + d i
  let high := fun j i => B (j+1) + d i + slack < α i j
  have h1 : ∀ j < m, ((P.filter (low j)).card : ℝ) ≤ 4*c*r.card := by
    intro j hj
    by_contra! hm
    have hpair := large_pair hm.le (hB j).1 h.cp.le
    apply (ht j hj _ (filter_subset _ _) _ (filter_subset _ _) hpair).1
    intro i hi k hk
    have he : α i (j+1) + slack < B j + d i := (mem_filter.mp hi).2
    have hh : B j ≤ β k j := (mem_filter.mp hk).2
    omega
  have h2 : ∀ j < m, ((P.filter (high j)).card : ℝ) ≤ 4*c*r.card := by
    intro j hj
    by_contra! hm
    have hpair := large_pair hm.le (hB (j+1)).2 h.cp.le
    apply (ht j hj _ (filter_subset _ _) _ (filter_subset _ _) hpair).2
    intro i hi k hk
    have he : B (j+1) + d i + slack < α i j := (mem_filter.mp hi).2
    have hh : β k (j+1) ≤ B (j+1) := (mem_filter.mp hk).2
    omega
  let bad := fun j i => low j i ∨ high j i
  have h3 : ∀ j < m, mass P (bad j) ≤ 4*c*r.card + 4*c*r.card := by
    intro j hj
    apply mass_split (P := low j) (Q := high j)
    · rw [SeparateHistories.mass_of_decision P (low j)]; exact h1 j hj
    · rw [SeparateHistories.mass_of_decision P (high j)]; exact h2 j hj
  let E := P.filter (fun i => ∃ j < m, bad j i)
  have he := all_but P bad m h3
  let G := P \ E
  have hg : G ⊆ P := sdiff_subset
  refine ⟨B,G,hg,?_,?_,fun j => (hB j).1⟩
  · have h4 : ((r \ P).card : ℝ) < c * r.card := h.light_left
    have h5 : ((r \ G).card : ℝ) ≤ ((r \ P).card : ℝ) + E.card := by
      have hsub : r \ G ⊆ (r \ P) ∪ E := by
        intro i hi
        simp only [G,mem_sdiff,mem_union] at hi ⊢
        tauto
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    rw [SeparateHistories.mass_of_decision P (fun i => ∃ j < m, bad j i)] at he
    change (E.card : ℝ) ≤ _ at he
    linarith only [h4,h5,he]
  · intro i hi j hj
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hi
    have hbad : ¬ bad j i := fun hv => hn (mem_filter.mpr ⟨hp,j,hj,hv⟩)
    exact ⟨not_lt.mp (fun he => hbad (.inl he)),not_lt.mp (fun he => hbad (.inr he))⟩

/-- A final rectangular test lets us discard the inputs not covered by a ratio. -/
lemma remove_small {G : Finset I} (h : Context r s' x z y e c K m)
    (hsize : ((r \ G).card : ℝ) ≤ (8*m+1)*c*r.card)
    (P : I → Prop) (hs : (s'.card:ℝ) ≤ 4*b.card)
    (move : ∀ A ⊆ G, (∀ i ∈ A, P i) → Big (r ×ˢ s') (A ×ˢ b) c → False) :
    ∃ A ⊆ G, ((r \ A).card:ℝ) ≤ (8*m+5)*c*r.card ∧ (∀ i ∈ A, ¬ P i) := by
  let M := G.filter P
  have hm : (M.card:ℝ) < 4*c*r.card := by
    by_contra! hu
    exact move M (filter_subset _ _) (fun _ hi => (mem_filter.mp hi).2)
      (large_pair hu hs h.cp.le)
  refine ⟨G \ M,sdiff_subset,?_,?_⟩
  · have hsub : r \ (G \ M) ⊆ r \ G ∪ M := by
      intro i hi
      simp only [mem_sdiff,mem_union] at hi ⊢
      tauto
    have ht : ((r \ (G \ M)).card:ℝ) ≤ ((r \ G).card : ℝ) + M.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    linarith only [ht,hm,hsize]
  · intro i hi he
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact hn (mem_filter.mpr ⟨hi,he⟩)

lemma row_hint [DecidableEq A] {f : I → A} {k : ℕ} (h : (a.image f).card ≤ k)
    (b : Finset J) : ((a ×ˢ b).image (row f)).card ≤ k := by
  apply le_trans _ h
  apply card_le_card
  rw [image_subset_iff]
  exact fun v hv => mem_image_of_mem _ (mem_product.mp hv).1

lemma col_hint [DecidableEq B] {g : J → B} {k : ℕ} (h : (b.image g).card ≤ k)
    (a : Finset I) : ((a ×ˢ b).image (col g)).card ≤ k := by
  apply le_trans _ h
  apply card_le_card
  rw [image_subset_iff]
  exact fun v hv => mem_image_of_mem _ (mem_product.mp hv).2

end
end ComparisonEngine
