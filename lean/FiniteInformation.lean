/-
  Finite conditional entropy for a uniform sample.
  We use natural logarithms and sum over the sample (no division by card).
  This convention permits empty cells and makes tree refinements additive.
-/
import Mathlib

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2200000
namespace FiniteInformation
noncomputable section
open Classical Finset
variable {Ω A B C D : Type}

def cell (s : Finset Ω) (f : Ω → A) (a : A) : Finset Ω :=
  s.filter fun i => f i = a

def pair (f : Ω → A) (g : Ω → B) : Ω → A × B := fun i => (f i,g i)

def det (s : Finset Ω) (p : Ω → A) (f : Ω → B) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, p i = p j → f i = f j

def co (s : Finset Ω) (p : Ω → A) (i : Ω) : ℝ := (cell s p (p i)).card

def vol (s : Finset Ω) (p : Ω → A) : ℝ := ∑ i ∈ s, Real.log (co s p i)

def info (s : Finset Ω) (f : Ω → B) (p : Ω → A) : ℝ :=
  vol s p - vol s (pair p f)

def null (Ω : Type) : Ω → Unit := fun _ => ()

def ent (s : Finset Ω) (f : Ω → A) : ℝ := info s f (null Ω)

variable {s : Finset Ω} {p : Ω → A} {f : Ω → B} {g : Ω → C} {i : Ω}

@[simp] lemma cell_iff {a : A} : i ∈ cell s p a ↔ i ∈ s ∧ p i = a :=
  mem_filter

lemma co_pos (h : i ∈ s) (p : Ω → A) : 0 < co s p i := by
  unfold co
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨i,cell_iff.mpr ⟨h,rfl⟩⟩)

lemma det.trans (h : det s p f) (k : det s f g) : det s p g :=
  fun i hi j hj he => k i hi j hj (h i hi j hj he)

lemma first_det : det s (pair p f) p :=
  fun _ _ _ _ e => (Prod.mk.inj e).1

lemma second_det : det s (pair p f) f :=
  fun _ _ _ _ e => (Prod.mk.inj e).2

lemma pair_det (h : det s p f) (k : det s p g) : det s p (pair f g) :=
  fun i hi j hj e => Prod.ext (h i hi j hj e) (k i hi j hj e)

lemma det.le_co (h : det s p f) (hi : i ∈ s) : co s p i ≤ co s f i := by
  apply Nat.cast_le.mpr
  refine card_le_card ?_
  intro j hj
  obtain ⟨hj,e⟩ := cell_iff.mp hj
  exact cell_iff.mpr ⟨hj,h j hj i hi e⟩

lemma det.le_vol (h : det s p f) : vol s p ≤ vol s f :=
  sum_le_sum fun i hi => Real.log_le_log (co_pos hi p) (h.le_co hi)

lemma nonneg (s : Finset Ω) (f : Ω → B) (p : Ω → A) : 0 ≤ info s f p :=
  sub_nonneg.mpr first_det.le_vol

lemma zero (h : det s p f) : info s f p = 0 := by
  refine sub_eq_zero.mpr (le_antisymm ?_ first_det.le_vol)
  exact (pair_det (fun _ _ _ _ h => h) h).le_vol

lemma chain (s : Finset Ω) (f : Ω → B) (g : Ω → C) (p : Ω → A) :
    info s (pair f g) p = info s f p + info s g (pair p f) := by
  have e : vol s (pair p (pair f g)) = vol s (pair (pair p f) g) := by
    apply le_antisymm
    all_goals
      apply det.le_vol
      intro i _ j _
      simp [pair, and_assoc]
  unfold info
  rw [e]
  ring

lemma obs_self (s : Finset Ω) (p : Ω → A) : det s p p :=
  fun _ _ _ _ e => e

lemma same_vol (h : det s p f) (k : det s f p) : vol s p = vol s f :=
  le_antisymm h.le_vol k.le_vol

lemma switch (s : Finset Ω) (f : Ω → B) (g : Ω → C) (p : Ω → A) :
    info s (pair f g) p = info s (pair g f) p := by
  unfold info
  congr 1
  apply same_vol
  all_goals
    intro i _ j _
    simp [pair, and_comm]

lemma sub_info (s : Finset Ω) (f : Ω → B) (g : Ω → C) (p : Ω → A) :
    info s f p ≤ info s g p + info s f (pair p g) := by
  rw [← chain, switch, chain]
  exact le_add_of_nonneg_right (nonneg ..)

lemma decode (h : det s (pair p g) f) : info s f p ≤ info s g p := by
  simpa only [zero h,add_zero] using sub_info s f g p

lemma co_pair (s : Finset Ω) (p : Ω → A) (f : Ω → B) (i : Ω) :
    co s (pair p f) i = co (cell s p (p i)) f i := by
  have h : cell s (pair p f) (pair p f i) = cell (cell s p (p i)) f (f i) := by
    ext j
    simp [pair, and_assoc]
  simp only [co,h]

lemma by_cells (s : Finset Ω) (f : Ω → B) (h : Ω → ℝ) :
    ∑ a ∈ s.image f, ∑ i ∈ cell s f a, h i = ∑ i ∈ s, h i :=
  sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi) _

lemma cells_vol (s : Finset Ω) (p : Ω → A) (f : Ω → B) :
    ∑ a ∈ s.image p, vol (cell s p a) f = vol s (pair p f) := by
  unfold vol
  rw [← by_cells s p (fun i => Real.log (co s (pair p f) i))]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro i hi
  rw [co_pair, (cell_iff.mp hi).2]

lemma cells_info (s : Finset Ω) (p : Ω → A) (f : Ω → B) (g : Ω → C) :
    ∑ a ∈ s.image p, info (cell s p a) f g = info s f (pair p g) := by
  unfold info
  rw [sum_sub_distrib,cells_vol,cells_vol]
  congr 1
  apply same_vol
  all_goals
    intro i _ j _
    simp [pair,and_assoc]

lemma cells_ent (s : Finset Ω) (p : Ω → A) (f : Ω → B) :
    ∑ a ∈ s.image p, ent (cell s p a) f = info s f p := by
  unfold ent
  rw [cells_info]
  unfold info
  congr 1
  all_goals
    apply same_vol
    all_goals
      intro i _ j _
      simp [pair,null]

lemma ent_value (s : Finset Ω) (f : Ω → B) :
    ent s f = ∑ i ∈ s, Real.log ((s.card:ℝ) / co s f i) := by
  unfold ent info vol
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have u : (s.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩) : (0:ℝ) < _).ne'
  rw [Real.log_div u (co_pos hi f).ne',co_pair]
  simp [co,cell,null]

/-- A finite version of the Gibbs bound. The weight assigned to an
output b can be subnormalized. -/
theorem coding (s : Finset Ω) (f : Ω → B) (q : B → ℝ)
    (hq : ∀ i ∈ s, 0 < q (f i))
    (hs : ∑ b ∈ s.image f, q b ≤ 1) :
    ent s f ≤ ∑ i ∈ s, -Real.log (q (f i)) := by
  have mass : ∑ i ∈ s, q (f i)/co s f i ≤ 1 := by
    rw [← by_cells s f]
    refine le_trans (sum_le_sum ?_) hs
    intro b hb
    have e : (∑ i ∈ cell s f b, q (f i)/co s f i) =
        ∑ _i ∈ cell s f b, q b/((cell s f b).card:ℝ) := by
      refine sum_congr rfl ?_
      intro i hi
      rw [co,(cell_iff.mp hi).2]
    rw [e,sum_const,nsmul_eq_mul]
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    have a := co_pos hx f
    unfold co at a
    exact le_of_eq (by field_simp)
  rw [ent_value]
  rw [← sub_nonpos,← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ s, ((s.card:ℝ)*(q (f i)/co s f i)-1) := by
        apply sum_le_sum
        intro i hi
        have a := co_pos hi f
        have b := hq i hi
        have c : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
        have h := Real.log_le_sub_one_of_pos (mul_pos c (div_pos b a))
        rw [Real.log_mul c.ne' (div_pos b a).ne',Real.log_div b.ne' a.ne'] at h
        rw [Real.log_div c.ne' a.ne']
        linarith
    _ ≤ 0 := by
      rw [sum_sub_distrib, ← mul_sum,sum_const,nsmul_eq_mul,mul_one]
      exact sub_nonpos.mpr (by simpa using mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg (α := ℝ) s.card))

theorem conditioning (s : Finset Ω) (f : Ω → B) (p : Ω → A) :
    info s f p ≤ ent s f := by
  rcases eq_empty_or_nonempty s with h|h
  · simp [h,ent,info,vol]
  have pos : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr h)
  rw [← cells_ent,ent_value,← by_cells s p]
  apply sum_le_sum
  intro a _
  let q := fun b => ((cell s f b).card:ℝ)/s.card
  have hp : ∀ i ∈ cell s p a, 0 < q (f i) := by
    intro i hi
    exact div_pos (co_pos (cell_iff.mp hi).1 f) pos
  have hm : ∑ b ∈ (cell s p a).image f, q b ≤ 1 := by
    have k : (∑ b ∈ s.image f, q b) = 1 := by
      unfold q
      rw [← sum_div]
      have u := card_eq_sum_card_fiberwise
        (f:=f) (s:=s) (t:=s.image f) (fun i hi => mem_image_of_mem f hi)
      have r : (∑ b ∈ s.image f, ((cell s f b).card:ℝ)) = s.card := by
        unfold cell
        exact_mod_cast u.symm
      rw [r,div_self pos.ne']
    exact le_trans (sum_le_sum_of_subset_of_nonneg (image_mono f (filter_subset _ _))
      (fun _ _ _ => by unfold q; positivity)) (le_of_eq k)
  apply le_trans (coding _ _ _ hp hm)
  apply le_of_eq
  refine sum_congr rfl ?_
  intro i hi
  rw [← Real.log_inv]
  simp [q,co]

theorem more (s : Finset Ω) (f : Ω → B) (p : Ω → A) (g : Ω → C) :
    info s f (pair p g) ≤ info s f p := by
  rw [← cells_info,← cells_ent s p f]
  exact sum_le_sum (fun _ _ => conditioning ..)

theorem monotone (h : det s p g) : info s f p ≤ info s f g := by
  have e : info s f p = info s f (pair g p) := by
    unfold info
    rw [same_vol (pair_det h (obs_self s p)) second_det,
      same_vol (pair_det (first_det.trans (pair_det h (obs_self s p))) second_det)
      (pair_det (first_det.trans second_det) second_det)]
  rw [e]
  exact more ..

lemma pair_lt (s : Finset Ω) (p : Ω → A) (f : Ω → B) (g : Ω → C) :
    info s (pair f g) p ≤ info s f p + info s g p := by
  rw [chain]
  gcongr
  exact more ..

lemma ent_size (s : Finset Ω) (f : Ω → B) :
    ent s f ≤ (s.card:ℝ)*Real.log ((s.image f).card) := by
  rcases eq_empty_or_nonempty s with h|h
  · simp [h,ent,info,vol]
  have pos : (0:ℝ) < (s.image f).card := Nat.cast_pos.mpr (card_pos.mpr (h.image _))
  have t := coding s f (fun _ => ((s.image f).card:ℝ)⁻¹)
    (fun _ _ => inv_pos.mpr pos) (by
      rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (mul_inv_cancel₀ pos.ne'))
  simpa [Real.log_inv,nsmul_eq_mul] using t

lemma ent_lo (s : Finset Ω) (p : Ω → A) (K : ℝ) (k : 0 < K)
    (h : ∀ i ∈ s, co s p i * K ≤ (s.card:ℝ)) :
    (s.card:ℝ)*Real.log K ≤ ent s p := by
  rw [ent_value, ← nsmul_eq_mul,← sum_const]
  refine sum_le_sum ?_
  intro i hi
  apply Real.log_le_log k
  exact (le_div_iff₀ (co_pos hi p)).mpr (by rw [mul_comm];exact h i hi)

lemma ent_chain (s : Finset Ω) (f : Ω → B) (g : Ω → C) :
    ent s (pair f g) = ent s f + info s g f := by
  unfold ent
  rw [chain]
  congr 1
  exact le_antisymm (monotone second_det)
    (monotone (pair_det (fun _ _ _ _ _ => rfl) (obs_self s f)))

theorem information_drop (s : Finset Ω) (f : Ω → B) (g : Ω → C) (p : Ω → A) :
    info s f p - info s f (pair p g) ≤ info s g p := by
  exact sub_le_iff_le_add.mpr (sub_info ..)

theorem compose_charge (s : Finset Ω) (z : Ω → D) (p : Ω → A)
    {I J : Type} (u : Ω → I) (w : Ω → J) (f : Ω → B) (g : Ω → C)
    (e : ℝ)
    (h : info s (pair f g) p ≤ e*(info s f u + info s g w)) :
    info s z p + e*(ent s u + ent s w) ≤
      info s z (pair p (pair f g)) + e*(ent s (pair u f) + ent s (pair w g)) := by
  rw [ent_chain,ent_chain s w]
  linarith [information_drop s z (pair f g) p]

lemma sub_cost {p : Ω → A} {g : Ω → C} (hd : det s (pair p g) f)
    (K : ℝ) (hk : (s.image g).card ≤ K) (hs : s.Nonempty) :
    info s f p ≤ (s.card:ℝ)*Real.log K := by
  have h : (0:ℝ) < (s.image g).card := Nat.cast_pos.mpr (card_pos.mpr (hs.image _))
  exact (decode hd).trans ((conditioning ..).trans ((ent_size ..).trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log h hk) (Nat.cast_nonneg _))))

/-- Two simultaneous upper bounds accrue along a partition tree. -/
def potential (s : Finset Ω) (u : Ω → A) (w : Ω → B) (e : ℝ) : ℝ :=
  vol s u + vol s w - e * ((s.card:ℝ)*Real.log s.card)

lemma node_balance (s : Finset Ω) (u : Ω → A) (w : Ω → B)
    (b : Ω → C) (e : ℝ) :
    potential s u w e =
        info s b u + info s b w - e*ent s b +
        ∑ c ∈ s.image b, potential (cell s b c) u w e := by
  have q (p' : Ω → A) : vol s (pair b p') = vol s (pair p' b) := by
    apply same_vol <;> intro i _ j _ <;> simp [pair,and_comm]
  have q' : vol s (pair b w) = vol s (pair w b) := by
    apply same_vol <;> intro i _ j _ <;> simp [pair,and_comm]
  have vnull (t : Finset Ω) : vol t (null Ω) = (t.card:ℝ)*Real.log t.card := by
    simp [vol,co,cell,null,nsmul_eq_mul]
  have vn : vol s (pair (null Ω) b) = vol s (pair b (null Ω)) := by
    apply same_vol <;> intro i _ j _ <;> simp [pair,null]
  unfold potential
  simp_rw [← vnull]
  rw [sum_sub_distrib,sum_add_distrib, ← mul_sum,cells_vol,cells_vol,cells_vol, q u,q']
  unfold ent info
  rw [vn]
  ring

def blocks (s : Finset Ω) (b : Ω → C) (i : Ω) : Finset Ω := cell s b (b i)

lemma blocks_eq {j : Ω} (hi : i ∈ s) (p : Ω → A) :
    blocks s p i = blocks s p j ↔ p i = p j := by
  constructor
  · intro h
    have k : i ∈ blocks s p i := cell_iff.mpr ⟨hi,rfl⟩
    rw [h] at k
    exact (cell_iff.mp k).2
  · intro h
    simp [blocks,h]

lemma eq_cell_of_det (h : det s p f) (k : det s f p) (hi : i ∈ s) :
    blocks s p i = blocks s f i := by
  ext j
  exact cell_iff.trans ((and_congr_right (fun hj =>
    ⟨h _ hj _ hi,k _ hj _ hi⟩)).trans cell_iff.symm)

lemma blocks_to : det s (blocks s p) p :=
  fun _ h _ _ e => (blocks_eq h _).mp e

lemma to_blocks : det s p (blocks s p) :=
  fun _ h _ _ e => (blocks_eq h _).mpr e

lemma info_equiv (h : det s f g) (k : det s g f) (p : Ω → A) :
    info s f p = info s g p :=
  le_antisymm (decode (second_det.trans k)) (decode (second_det.trans h))

lemma block_info (s : Finset Ω) (f : Ω → B) (p : Ω → A) :
    info s (blocks s f) p = info s f p :=
  info_equiv blocks_to to_blocks _

lemma block_ent (s : Finset Ω) (f : Ω → B) :
    ent s (blocks s f) = ent s f := block_info ..

def branch (f : Ω → B) (l : B → Ω → C) : Ω → B × C :=
  pair f (fun i => l (f i) i)

lemma in_branch (s : Finset Ω) (f : Ω → B) (l : B → Ω → C) (i : Ω) :
    blocks s (branch f l) i = blocks (cell s f (f i)) (l (f i)) i := by
  ext j
  simp only [blocks,cell_iff,branch,pair,Prod.mk.injEq,and_assoc]
  exact and_congr_right fun _ => and_congr_right fun he => by rw [he]

lemma branch_info (s : Finset Ω) (f : Ω → B) (l : B → Ω → C) (p : Ω → A) :
    info s (branch f l) p = info s f p +
      ∑ b ∈ s.image f, info (cell s f b) (l b) p := by
  unfold branch
  rw [chain]
  congr 1
  have h : det s (pair p f) (pair f p) := pair_det second_det first_det
  have k : det s (pair f p) (pair p f) := pair_det second_det first_det
  rw [le_antisymm (monotone (f:=fun i => l (f i) i) h) (monotone k),← cells_info]
  apply sum_congr rfl
  intro b _
  apply info_equiv
  all_goals
    intro i hi j hj
    simp only [(cell_iff.mp hi).2,(cell_iff.mp hj).2,imp_self]

lemma branch_ent (s : Finset Ω) (f : Ω → B) (l : B → Ω → C) :
    ent s (branch f l) = ent s f + ∑ b ∈ s.image f, ent (cell s f b) (l b) :=
  branch_info ..

def credit (cost : Finset Ω → ℝ) (s : Finset Ω) (f : Ω → B) : ℝ :=
  ∑ i ∈ s, cost (blocks s f i)

lemma credit_branch (cost : Finset Ω → ℝ) (s : Finset Ω) (f : Ω → B)
    (l : B → Ω → C) :
    credit cost s (branch f l) =
    ∑ b ∈ s.image f, credit cost (cell s f b) (l b) := by
  unfold credit
  rw [← by_cells s f]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i hi
  rw [in_branch,(cell_iff.mp hi).2]

/-- One refinement can use two distinct observations u and w.
    A fixed credit per sample can be reserved at specified terminal cells. -/
def Step (u : Ω → A) (w : Ω → B) (e : ℝ) (cost : Finset Ω → ℝ)
    (t : Finset Ω) (f : Ω → C) : Prop :=
    info t f u + info t f w - e*ent t f + t.card*cost t ≤ credit cost t f

def valid (s : Finset Ω) (good : Finset Ω → Prop) (f : Ω → C) : Prop :=
  ∀ i ∈ s, good (blocks s f i)

theorem branch_step (u : Ω → A) (w : Ω → B) (e : ℝ) (cost : Finset Ω → ℝ)
    (t : Finset Ω) (f : Ω → C) (l : C → Ω → D)
    (hq : Step u w e cost t f)
    (hl : ∀ a ∈ t.image f, Step u w e cost (cell t f a) (l a)) :
    Step u w e cost t (branch f l) := by
  unfold Step at *
  have q := sum_le_sum hl
  rw [sum_add_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum] at q
  have m : (∑ c ∈ t.image f, ((cell t f c).card:ℝ)*cost (cell t f c)) =
      credit cost t f := by
    unfold credit
    rw [← by_cells t f]
    apply sum_congr rfl
    intro c _
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro i hi
    rw [blocks,(cell_iff.mp hi).2]
  rw [m] at q
  rw [branch_info,branch_info,branch_ent,credit_branch]
  linarith

theorem block_step (u : Ω → A) (w : Ω → B) (e : ℝ) (cost : Finset Ω → ℝ)
    (t : Finset Ω) (f : Ω → C) (hq : Step u w e cost t f) :
    Step u w e cost t (blocks t f) := by
  have he : credit cost t (blocks t f) = credit cost t f := by
    exact sum_congr rfl fun _ hi => congrArg cost (eq_cell_of_det blocks_to to_blocks hi)
  unfold Step
  rw [he,block_info,block_info,block_ent]
  exact hq

theorem affordable_partition (u : Ω → A) (w : Ω → B) (e : ℝ)
    (cost : Finset Ω → ℝ) (domain leaf : Finset Ω → Prop) (s : Finset Ω)
    (hs : domain s)
    (move : ∀ t, domain t → leaf t ∨
        ∃ (D : Type) (f : Ω → D), Step u w e cost t f ∧
         ∀ a ∈ t.image f, cell t f a ⊂ t ∧ domain (cell t f a)) :
    ∃ label : Ω → Finset Ω, Step u w e cost s label ∧ valid s leaf label := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases move s hs with stop|⟨D,f,q,d⟩
    · refine ⟨fun _ => s, ?_, ?_⟩
      · have k : ∀ p : Ω → A, det s p (fun _ => s) := fun _ _ _ _ _ _ => rfl
        have k' : det s w (fun _ => s) := fun _ _ _ _ _ => rfl
        have k'' : det s (null Ω) (fun _ => s) := fun _ _ _ _ _ => rfl
        unfold Step ent
        rw [zero (k u),zero k',zero k'']
        simp [credit,blocks,cell,nsmul_eq_mul]
      · intro i hi
        simpa [blocks,cell] using stop
    · have work : ∀ a : D, ∃ l : Ω → Finset Ω, a ∈ s.image f →
          Step u w e cost (cell s f a) l ∧ valid (cell s f a) leaf l := by
        intro a
        by_cases h : a ∈ s.image f
        · obtain ⟨l,hl⟩ := ih _ (d a h).1 (d a h).2
          exact ⟨l,fun _ => hl⟩
        · exact ⟨fun _ => ∅,fun t => (h t).elim⟩
      choose l hl using work
      refine ⟨blocks s (branch f l), block_step _ _ _ _ _ _
        (branch_step _ _ _ _ _ _ l q fun a h => (hl a h).1), ?_⟩
      intro i hi
      rw [eq_cell_of_det blocks_to to_blocks hi,in_branch]
      exact (hl (f i) (mem_image_of_mem f hi)).2 i (cell_iff.mpr ⟨hi,rfl⟩)

lemma marginal_le (s : Finset Ω) (f : Ω → B) :
    ent s f ≤ s.card * Real.log (s.card:ℝ) := by
  rcases eq_empty_or_nonempty s with h|h
  · simp [h,ent,info,vol]
  have hp : (0:ℝ) < (s.image f).card := Nat.cast_pos.mpr (card_pos.mpr (h.image _))
  exact (ent_size s f).trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log hp (by exact_mod_cast card_image_le)) (Nat.cast_nonneg _))

theorem total_cost (s : Finset Ω) (f : Ω → C) (u : Ω → A) (w : Ω → B)
    {cost : Finset Ω → ℝ} {e K : ℝ} (h : Step u w e cost s f) (he : 0 ≤ e)
    (hl : 0 ≤ cost s) (hh : ∀ i ∈ s, cost (blocks s f i) ≤ K) :
    info s f u + info s f w ≤ e*(s.card*Real.log (s.card:ℝ)) + s.card*K := by
  have c : credit cost s f ≤ s.card*K := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hh
  unfold Step at h
  linarith [mul_le_mul_of_nonneg_left (marginal_le s f) he,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.card) hl]

/-- The special rectangle can use a nonconstant label.
    Only flags are needed on the other rectangles. -/
lemma branch_budget (s : Finset Ω) (f : Ω → C) (l : C → Ω → D)
    (u : Ω → A) (w : Ω → B) (a : C) (ha : a ∈ s.image f)
    (hd : ∀ b ∈ s.image f, b ≠ a → det (cell s f b) (null Ω) (l b))
    (hw : det (cell s f a) w (l a))
    (hlog : ent s f ≤ s.card*4) (R H : ℝ)
    (hr : info (cell s f a) (l a) u ≤ (cell s f a).card * R)
    (hh : (cell s f a).card * H ≤ ent (cell s f a) (l a))
    (e : ℝ) (he : 0 ≤ e)
    (hgap : 8*s.card + (cell s f a).card*R ≤ e*((cell s f a).card*H)) :
    info s (branch f l) u + info s (branch f l) w ≤ e*ent s (branch f l) := by
  have q {I : Type} (v : Ω → I) :
      (∑ b ∈ s.image f, info (cell s f b) (l b) v) =
        info (cell s f a) (l a) v := by
    apply sum_eq_single_of_mem a ha
    intro b hb hba
    exact zero ((show det (cell s f b) v (null Ω) from
      fun _ _ _ _ _ => rfl).trans (hd b hb hba))
  rw [branch_info,branch_info,q,q,zero hw,branch_ent]
  have u1 := (conditioning s f u).trans hlog
  have u2 := (conditioning s f w).trans hlog
  have u3 : (cell s f a).card * H ≤ ent s f +
      ∑ b ∈ s.image f, ent (cell s f b) (l b) := by
    refine hh.trans (le_trans ?_ (le_add_of_nonneg_left (nonneg ..)))
    exact single_le_sum (f:=fun b => ent (cell s f b) (l b)) (fun _ _ => nonneg ..) ha
  linarith [mul_le_mul_of_nonneg_left u3 he]

/- A variational form of the separate-history refinement.
   Use an injective observable (p₀,z). In the sum-product application
   p₀ includes (T,Y), so z fixes the sample inside each p₀-cell. -/

def keep (s : Finset Ω) (B : ℝ) (p : Ω → A) (i : Ω) : A × Option Ω :=
  (p i, if Real.log (co s p i) < B then some i else none)

def remnant (s : Finset Ω) (B : ℝ) (p : Ω → A) : ℝ :=
  ∑ i ∈ s, max 0 (Real.log (co s p i) - B)

lemma keep_prior (s : Finset Ω) (B : ℝ) (p : Ω → A) : det s (keep s B p) p :=
  fun _ _ _ _ e => (Prod.mk.inj e).1

lemma fixed_co {s : Finset Ω} {p : Ω → A} {i : Ω} (hi : i ∈ s)
    (h : ∀ j ∈ s, p j = p i → j = i) : co s p i = 1 := by
  have q : cell s p (p i) = {i} := by
    ext j
    rw [cell_iff,mem_singleton]
    exact ⟨fun k => h j k.1 k.2, fun k => by subst j;exact ⟨hi,rfl⟩⟩
  simp [co,q]

lemma co_one (hi : i ∈ s) (p : Ω → A) : 1 ≤ co s p i := by
  have a : 0 < (cell s p (p i)).card := card_pos.mpr ⟨i,cell_iff.mpr ⟨hi,rfl⟩⟩
  unfold co
  exact_mod_cast Nat.succ_le_of_lt a

lemma keep_small {b : ℝ} (hi : i ∈ s) (h : Real.log (co s p i) < b) :
    co s (keep s b p) i = 1 := by
  apply fixed_co hi
  intro j hj he
  have e := keep_prior s b p j hj i hi he
  have k : co s p j = co s p i := by rw [co,co,e]
  have r := (Prod.mk.inj he).2
  simpa [k,h] using r

lemma keep_large {b : ℝ} (h : b ≤ Real.log (co s p i)) :
    blocks s (keep s b p) i = blocks s p i := by
  ext j
  rw [blocks,blocks,cell_iff,cell_iff]
  refine and_congr_right fun hj => ⟨fun he => (Prod.mk.inj he).1, fun he => ?_⟩
  have k : co s p j = co s p i := by rw [co,co,he]
  simp [keep,he,k,h.not_gt]

lemma keep_code {b : ℝ} (hi : i ∈ s) :
    co s (keep s b p) i = 1 ∨ b ≤ Real.log (co s (keep s b p) i) := by
  by_cases h : Real.log (co s p i) < b
  · exact Or.inl (keep_small hi h)
  right
  change b ≤ Real.log ((blocks s (keep s b p) i).card:ℝ)
  rw [keep_large (not_lt.mp h)]
  exact not_lt.mp h

lemma injective_info (s : Finset Ω) (z : Ω → B) (p : Ω → A)
    (hinj : det s (pair p z) id) : info s z p = vol s p := by
  have v : vol s (pair p z) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [fixed_co hi (fun j hj he => hinj _ hj _ hi he),Real.log_one]
  rw [info,v,sub_zero]

lemma remnant_low (s : Finset Ω) (b : ℝ) (p : Ω → A) :
    vol s p - s.card*b ≤ remnant s b p := by
  rw [← nsmul_eq_mul,← sum_const,vol,← sum_sub_distrib]
  exact sum_le_sum fun _ _ => le_max_right .. 

lemma remnant_high (s : Finset Ω) {b : ℝ} (hb : 0 ≤ b) (p : Ω → A) :
    remnant s b p ≤ vol s (keep s b p) := by
  apply sum_le_sum
  intro i hi
  apply max_le (Real.log_nonneg (co_one hi _))
  by_cases h : Real.log (co s p i) < b
  · exact (sub_nonpos.mpr h.le).trans (Real.log_nonneg (co_one hi _))
  change _ ≤ Real.log ((blocks s (keep s b p) i).card:ℝ)
  rw [keep_large (not_lt.mp h)]
  exact sub_le_self _ hb

lemma remnant_eq {b : ℝ} (h : det s p f) (k : det s f p) :
    remnant s b p = remnant s b f := by
  apply sum_congr rfl
  intro i hi
  rw [le_antisymm (h.le_co hi) (k.le_co hi)]

lemma remnant_cut (s : Finset Ω) (b : ℝ) (p : Ω → A) (f : Ω → B) :
    remnant s b p - remnant s b (pair p f) ≤ info s f (keep s b p) := by
  unfold remnant info vol
  rw [← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  by_cases h : Real.log (co s p i) < b
  · rw [max_eq_left (sub_nonpos.mpr h.le)]
    exact (sub_nonpos.mpr (le_max_left ..)).trans (sub_nonneg.mpr
       (Real.log_le_log (co_pos hi _) (first_det.le_co hi)))
  have q := keep_large (not_lt.mp h)
  unfold blocks at q
  rw [max_eq_right (sub_nonneg.mpr (not_lt.mp h)),co_pair,co_pair s (keep s b p),q]
  have r : co s (keep s b p) i = co s p i := by rw [co,q,co]
  rw [r]
  linarith [le_max_right (0:ℝ) (Real.log (co (cell s p (p i)) f i) - b)]

def score (s : Finset Ω) (p : Ω → A) (b e : ℝ) (u : Ω → B) (w : Ω → C) : ℝ :=
  remnant s b (pair p (pair u w)) + e*(ent s u + ent s w)

lemma block_score (s : Finset Ω) (p : Ω → A) (b e : ℝ) (u : Ω → B) (w : Ω → C) :
    score s p b e (blocks s u) (blocks s w) = score s p b e u w := by
  unfold score
  rw [block_ent,block_ent]
  congr 1
  apply remnant_eq
  · exact pair_det first_det (second_det.trans
      (pair_det (first_det.trans blocks_to) (second_det.trans blocks_to)))
  · exact pair_det first_det (second_det.trans
      (pair_det (first_det.trans to_blocks) (second_det.trans to_blocks)))

lemma cut_score (s : Finset Ω) (p : Ω → A) (b e : ℝ) (u : Ω → B) (w : Ω → C)
    {I J : Type} (f : Ω → I) (g : Ω → J)
    (h : score s p b e (pair u f) (pair w g) ≤ score s p b e u w) :
    e*(info s f u + info s g w) ≤ info s (pair f g) (keep s b (pair p (pair u w))) := by
  have he : remnant s b (pair p (pair (pair u f) (pair w g))) =
      remnant s b (pair (pair p (pair u w)) (pair f g)) := by
    apply remnant_eq
    all_goals
      intro i _ j _
      simp only [pair,Prod.mk.injEq]
      tauto
  unfold score at h
  rw [he,ent_chain,ent_chain s w] at h
  linarith [remnant_cut s b (pair p (pair u w)) (pair f g)]

theorem separate_max [Fintype Ω] (s : Finset Ω) (p : Ω → A)
    (x : Ω → B) (z : Ω → C) (b e : ℝ) :
    ∃ u w : Ω → Finset Ω, det s x u ∧ det s z w ∧
      (∀ {I J : Type} (f : Ω → I) (g : Ω → J), det s x f → det s z g →
        score s p b e f g ≤ score s p b e u w) := by
  let candidates := (univ : Finset ((Ω → Finset Ω) × (Ω → Finset Ω))).filter
    (fun a => det s x a.1 ∧ det s z a.2)
  have h : candidates.Nonempty := by
    exact ⟨(fun _ => ∅,fun _ => ∅),mem_filter.mpr
      ⟨mem_univ _,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩
  obtain ⟨⟨u,w⟩,hw,he⟩ := exists_max_image candidates
    (fun a => score s p b e a.1 a.2) h
  exact ⟨u,w,(mem_filter.mp hw).2.1,(mem_filter.mp hw).2.2,
    fun f g hf hg => (block_score s p b e f g).symm.le.trans
      (he (blocks s f,blocks s g) (mem_filter.mpr
        ⟨mem_univ _,hf.trans to_blocks,hg.trans to_blocks⟩))⟩

def publicLabel (s : Finset Ω) (b : ℝ) (p : Ω → A) (u w : Ω → Finset Ω) :=
  keep s b (pair p (pair u w))

/-- Choose two separate histories once, uniformly for all possible further cuts.
    On the small cells disclose the sample. For larger cells the label is the
    original observation and the two histories. -/
theorem separate_histories [Fintype Ω] (s : Finset Ω) (p : Ω → A)
    (x : Ω → B) (z : Ω → C) (hinj : det s (pair p z) id)
    {b e : ℝ} (hb : 0 ≤ b) (he : 0 ≤ e) :
    ∃ u w : Ω → Finset Ω, det s x u ∧ det s z w ∧
    let P := publicLabel s b p u w
    det s P (pair p (pair u w)) ∧
    (∀ i ∈ s, co s P i = 1 ∨ b ≤ Real.log (co s P i)) ∧
    info s z p - s.card*b - e*(ent s x + ent s z) ≤ info s z P ∧
    (∀ {I J : Type} (f : Ω → I) (g : Ω → J), det s x f → det s z g →
        e*(info s f u + info s g w) ≤ info s (pair f g) P) := by
  obtain ⟨u,w,hu,hw,hm⟩ := separate_max s p x z b e
  let P := publicLabel s b p u w
  have hP : det s P (pair p (pair u w)) := keep_prior _ _ _
  refine ⟨u,w,hu,hw,hP,fun _ hi => keep_code hi,?_,?_⟩
  · have h0 := hm (null Ω) (null Ω) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
    have q0 : remnant s b (pair p (pair (null Ω) (null Ω))) = remnant s b p :=
      remnant_eq first_det (pair_det (obs_self s p) (fun _ _ _ _ _ => rfl))
    unfold score at h0
    rw [q0,show ent s (null Ω) = 0 from zero (obs_self s _)] at h0
    have h1 : ent s u ≤ ent s x :=
      decode (second_det.trans hu)
    have h2 : ent s w ≤ ent s z :=
      decode (second_det.trans hw)
    have h3 : det s (pair P z) id :=
      (pair_det (first_det.trans (hP.trans first_det)) second_det).trans hinj
    change _ ≤ info s z P
    rw [injective_info s z p hinj,injective_info s z P h3]
    have h4 : remnant s b (pair p (pair u w)) ≤ vol s P := remnant_high _ hb _
    linarith [remnant_low s b p,mul_le_mul_of_nonneg_left (add_le_add h1 h2) he]
  · intro I J f g hf hg
    exact cut_score _ _ _ _ _ _ f g (hm _ _ (pair_det hu hf) (pair_det hw hg))

end
end FiniteInformation
