/-
  Local decoding for the mixed sum-product argument.
  The valuation is a Mathlib valuation with values in Z multiplicatively
  written, with zero adjoined. The signed order at 0 is a dummy value.
-/
import Mathlib

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1600000
open Finset
namespace LocalSumProduct
noncomputable section
open Classical
variable {F : Type} [Field F] (v : Valuation F (WithZero (Multiplicative ℤ)))

def ord (x : F) : ℤ := -(v x).log

def Near (n : ℤ) (x y : F) : Prop := v (x-y) ≤ WithZero.exp (-n)

lemma ord_mul (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    ord v (x*y) = ord v x + ord v y := by
  unfold ord
  rw [map_mul, WithZero.log_mul ((map_ne_zero v).mpr hx)
    ((map_ne_zero v).mpr hy)]
  omega

lemma exp_ord (x : F) (hx : x ≠ 0) : WithZero.exp (-ord v x) = v x := by
  simp only [ord,neg_neg,WithZero.exp_log ((map_ne_zero v).mpr hx)]

variable {v} {x y z t a b d : F} {m n : ℤ}

lemma weaken (h : Near v n x y) (h' : m ≤ n) : Near v m x y :=
  le_trans h (WithZero.exp_le_exp.mpr (neg_le_neg h'))

lemma swap (h : Near v n x y) : Near v n y x := by
  unfold Near
  rw [v.map_sub_swap]
  exact h

lemma chain (h : Near v n x y) (h' : Near v n y z) : Near v n x z := by
  unfold Near
  rw [show x-z=x-y+(y-z) by ring]
  exact v.map_add_le h h'

lemma sub (h : Near v n x y) (h' : Near v n z t) : Near v n (x-z) (y-t) := by
  unfold Near
  rw [show x-z-(y-t)=x-y-(z-t) by ring]
  exact v.map_sub_le h h'

lemma scale (h : Near v n x y) (hz : z ≠ 0) :
    Near v (n + ord v z) (z*x) (z*y) := by
  unfold Near
  rw [show -(n + ord v z) = -ord v z + -n by omega,
      WithZero.exp_add,exp_ord v z hz, ← mul_sub, map_mul]
  exact mul_le_mul_of_nonneg_left h zero_le

lemma not_near (h : ¬ Near v n x y) : x-y ≠ 0 ∧ ord v (x-y) < n := by
  have hz : x-y ≠ 0 := by
    intro e
    apply h
    simp [Near,e]
  have b : ¬ WithZero.exp (-ord v (x-y)) ≤ WithZero.exp (-n) := by
    rw [exp_ord v _ hz]
    exact h
  rw [WithZero.exp_le_exp] at b
  exact ⟨hz,by omega⟩

lemma stable (ht : t ≠ 0) (h : Near v n a t) (hm : ord v t < n) :
    a ≠ 0 ∧ ord v a = ord v t := by
  have e : v (a-t) < v t := lt_of_le_of_lt h (by
    rw [← exp_ord v t ht,WithZero.exp_lt_exp]
    omega)
  have he := v.map_eq_of_sub_lt e
  refine ⟨(map_ne_zero v).mp (he.symm ▸ (map_ne_zero v).mpr ht),?_⟩
  simp only [ord, he]

lemma unscale (h : Near v (n+ord v z) (z*x) (z*y)) (hz : z ≠ 0) :
    Near v n x y := by
  unfold Near at *
  rw [show -(n + ord v z) = -ord v z + -n by omega,
      WithZero.exp_add,exp_ord v z hz, ← mul_sub, map_mul] at h
  exact (mul_le_mul_iff_right₀ (lt_of_le_of_ne zero_le ((map_ne_zero v).mpr hz).symm)).mp h

def Rel (v : Valuation F (WithZero (Multiplicative ℤ))) (g : ℤ) (z r : F) : Prop :=
  Near v g (z/r) 1

lemma near_ratio {g : ℤ} (ht : t ≠ 0) (hz : z ≠ 0) (hg : 0 < g)
    (ha : Near v n a t) (hb : Near v n (z*b) t)
    (hm : ord v t + g ≤ n) :
    a ≠ 0 ∧ b ≠ 0 ∧ Rel v g z (a/b) := by
  obtain ⟨ha0,ho⟩ := stable ht ha (by omega)
  obtain ⟨hb0,_⟩ := stable ht hb (by omega)
  have hbn : b ≠ 0 := right_ne_zero_of_mul hb0
  refine ⟨ha0,hbn,?_⟩
  apply unscale (z := a) _ ha0
  rw [mul_one,show a*(z/(a/b))=z*b by field_simp]
  exact weaken (chain hb (swap ha)) (by omega)

theorem same_class {g : ℤ} {r : F} (hr : r ≠ 0) (hy : y ≠ 0)
    (hg : 0 < g) (hx : Rel v g x r) (hh : Rel v g y r) :
    Rel v g x y := by
  have e : ord v (1 : F) = 0 := by simp [ord]
  have h := (stable one_ne_zero hh (by omega)).2
  have h' := chain hx (swap hh)
  apply unscale (z := y/r) _ (div_ne_zero hy hr)
  rw [h,e,add_zero,mul_one,show y/r*(x/y)=x/r by field_simp]
  exact h'

lemma read_product {s y₀ : F} {i j : ℤ} (hz : z ≠ 0)
    (hs : t=z*(s-y)) (hy : Near v (j-1) y₀ y)
    (ha : i-ord v z < j) : Near v i (z*(s-y₀)) t := by
  rw [hs]
  have h : Near v (j-1) s s := by simp [Near]
  exact weaken (scale (sub h hy) hz) (by omega)

lemma read_summand {s t₀ : F} {i j : ℤ} (hz : z ≠ 0)
    (hs : t=z*(s-y)) (ht : Near v (i-1) t₀ t)
    (hb : j < i-ord v z) : Near v j (s-t₀/z) y := by
  apply unscale _ hz
  have h : Near v (i-1) (z*s) (z*s) := by simp [Near]
  have h' := sub h ht
  rw [show z*s-t=z*y by rw [hs]; ring,
      show z*s-t₀=z*(s-t₀/z) by field_simp] at h'
  exact weaken h' (by omega)

/-- A collision at the observed S,Z forces a relative congruence
unless the two products were already in the same target ball. -/
theorem collision {g i j k : ℤ} {s t' y' t₀ t₁ y₀ y₁ : F}
    (hz : z ≠ 0) (hs : t=z*(s-y)) (hs' : t'=z*(s-y'))
    (hg : 0 < g) (hj : i + g ≤ j) (hk : j ≤ k + ord v z)
    (hu : Near v (j-1) t₀ t) (hu' : Near v (j-1) t₁ t')
    (hw : Near v (k-1) y₀ y) (hw' : Near v (k-1) y₁ y')
    (distinct : ¬ Near v i t t') :
    t₀-t₁ ≠ 0 ∧ y₁-y₀ ≠ 0 ∧ Rel v g z ((t₀-t₁)/(y₁-y₀)) := by
  obtain ⟨hne,ho⟩ := not_near distinct
  have b := scale (sub hw' hw) hz
  rw [show z * (y'-y)=t-t' by rw [hs,hs']; ring] at b
  exact near_ratio hne hz hg (sub hu hu') (weaken b (by omega)) (by omega)

def centres (R V : Finset F) : Finset F :=
  (((R ×ˢ R) ×ˢ (V ×ˢ V)).image (fun p => (p.1.1 - p.1.2)/(p.2.1 - p.2.2))).erase 0

lemma card_centres (R V : Finset F) :
    (centres R V).card ≤ R.card^2 * V.card^2 := by
  unfold centres
  refine (card_le_card (erase_subset _ _)).trans (card_image_le.trans ?_)
  simp only [card_product, sq, le_refl]

lemma in_centres {R V : Finset F} {t₀ t₁ y₀ y₁ : F}
    (ht₀ : t₀ ∈ R) (ht₁ : t₁ ∈ R) (hy₀ : y₀ ∈ V) (hy₁ : y₁ ∈ V)
    (hn : t₀-t₁ ≠ 0) (hd : y₁-y₀ ≠ 0) :
    (t₀-t₁)/(y₁-y₀) ∈ centres R V :=
  mem_erase.mpr ⟨div_ne_zero hn hd, mem_image.mpr ⟨((t₀,t₁),(y₁,y₀)),
    mem_product.mpr ⟨mem_product.mpr ⟨ht₀,ht₁⟩,mem_product.mpr ⟨hy₁,hy₀⟩⟩, rfl⟩⟩

/-- Any collection of parent balls of mass at least d atoms admits
a cover by representatives charged to pairwise disjoint balls.
The atoms can repeat the same field values. -/
theorem parent_cover {Ω : Type} (v : Valuation F (WithZero (Multiplicative ℤ)))
    (f : Ω → F) (j : Ω → ℤ) (d : ℕ) (P W : Finset Ω)
    (hm : ∀ x ∈ P, d ≤ (W.filter fun u => Near v (j x) (f u) (f x)).card) :
    ∃ R : Finset F, R.card*d ≤ W.card ∧
      ∀ x ∈ P, ∃ r ∈ R, Near v (j x) r (f x) := by
  induction P using Finset.strongInductionOn generalizing W with
  | _ P ih =>
    rcases eq_empty_or_nonempty P with rfl | hp
    · exact ⟨∅, by simp, by simp⟩
    obtain ⟨x,hx,mx⟩ := exists_max_image P j hp
    let S := P.filter fun y => ¬Near v (j y) (f x) (f y)
    let B := W.filter fun u => Near v (j x) (f u) (f x)
    have subS : S ⊂ P := by
      refine ⟨filter_subset _ _,fun hn => ?_⟩
      exact (mem_filter.mp (hn hx)).2 (by simp [Near])
    have hm' : ∀ y ∈ S, d ≤ ((W \ B).filter fun u => Near v (j y) (f u) (f y)).card := by
      intro y hy
      obtain ⟨hpy,hxy⟩ := mem_filter.mp hy
      apply (hm y hpy).trans
      apply card_le_card
      intro u hu
      obtain ⟨hw,hu'⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hw,?_⟩,hu'⟩
      intro hb
      have e := (mem_filter.mp hb).2
      exact hxy (chain (weaken (swap e) (mx y hpy)) hu')
    obtain ⟨R,hr,hR⟩ := ih S subS _ hm'
    refine ⟨insert (f x) R,?_,?_⟩
    · have k : d ≤ B.card := hm x hx
      have b : B.card ≤ W.card := card_le_card (filter_subset _ _)
      have a := Nat.mul_le_mul_right d (card_insert_le (f x) R)
      rw [card_sdiff_of_subset (show B ⊆ W from filter_subset _ _)] at hr
      rw [add_mul,one_mul] at a
      omega
    · intro y hy
      by_cases u : Near v (j y) (f x) (f y)
      · exact ⟨f x,mem_insert_self ..,u⟩
      obtain ⟨r,hr,er⟩ := hR y (mem_filter.mpr ⟨hy,u⟩)
      exact ⟨r,mem_insert_of_mem hr,er⟩

/-- When the prior product and summand have aligned depth bounds,
outside the ratio list, observations cannot mix two target balls. -/
theorem outside_decodes {R V : Finset F} {g i j k j' k' : ℤ}
    {s t' y' : F}
    (hz : z ≠ 0) (hs : t=z*(s-y)) (hs' : t'=z*(s-y'))
    (hg : 0 < g) (hj : i+g ≤ j) (hjj : j ≤ j')
    (hk : j ≤ k + ord v z) (hk' : j' ≤ k' + ord v z)
    (hu : ∃ u ∈ R, Near v (j-1) u t)
    (hu' : ∃ u ∈ R, Near v (j'-1) u t')
    (hw : ∃ w ∈ V, Near v (k-1) w y)
    (hw' : ∃ w ∈ V, Near v (k'-1) w y')
    (hbad : ∀ r ∈ centres R V, ¬ Rel v g z r) :
    Near v i t t' := by
  by_contra h
  obtain ⟨t₀,ht₀,hu⟩ := hu
  obtain ⟨t₁,ht₁,hu'⟩ := hu'
  obtain ⟨y₀,hy₀,hw⟩ := hw
  obtain ⟨y₁,hy₁,hw'⟩ := hw'
  obtain ⟨hn,hd,hrel⟩ := collision (k := min k k') hz hs hs' hg hj (by omega)
    hu (weaken hu' (by omega)) (weaken hw (by omega)) (weaken hw' (by omega)) h
  exact hbad _ (in_centres ht₀ ht₁ hy₀ hy₁ hn hd) hrel

/-- The set of sample atoms in the ball with a given field centre. -/
def atoms {Ω : Type} (v : Valuation F (WithZero (Multiplicative ℤ))) (W : Finset Ω)
    (f : Ω → F) (a : F) (n : ℤ) : Finset Ω :=
  W.filter fun w => Near v n (f w) a

variable {Ω : Type} {W : Finset Ω} {f : Ω → F} {D : ℕ}

def First (v : Valuation F (WithZero (Multiplicative ℤ))) (W : Finset Ω)
    (f : Ω → F) (a : F) (D : ℕ) (n : ℤ) : Prop :=
  (atoms v W f a n).card ≤ D ∧
  ∀ j : ℤ, j < n → D < (atoms v W f a j).card

lemma same_atoms (h : Near v n x y) :
    atoms v W f x n = atoms v W f y n := by
  refine filter_congr ?_
  intro w _
  exact ⟨fun u => chain u h,fun u => chain u (swap h)⟩

lemma same_first (h : First v W f x D n) (hn : Near v n x y) :
    First v W f y D n := by
  constructor
  · rw [← same_atoms hn]
    exact h.1
  · intro j hj
    rw [← same_atoms (weaken hn hj.le)]
    exact h.2 j hj

lemma first_unique (h : First v W f x D n) (h' : First v W f x D m) : n=m := by
  rcases lt_trichotomy n m with he|he|he
  · exact ((not_lt_of_ge h.1) (h'.2 _ he)).elim
  · exact he
  · exact ((not_lt_of_ge h'.1) (h.2 _ he)).elim

theorem same_index (h : First v W f x D n) (h' : First v W f y D m)
    (hn : Near v n x y) :
    n=m ∧ atoms v W f x n = atoms v W f y m := by
  have u := first_unique (same_first h hn) h'
  exact ⟨u,by rw [← u];exact same_atoms hn⟩

theorem first_exists (v : Valuation F (WithZero (Multiplicative ℤ)))
    (W : Finset Ω) (f : Ω → F) (a : F) (D : ℕ)
    (hd : D < W.card) (hlight : (W.filter fun w => f w = a).card ≤ D) :
    ∃ n, First v W f a D n := by
  have r : ∃ r : ℤ, ∀ w ∈ W, -r ≤ ord v (f w-a) ∧ ord v (f w-a) < r := by
    obtain ⟨i,_,hi⟩ := exists_max_image W (fun w => |ord v (f w-a)|)
      (card_pos.mp (by omega))
    refine ⟨|ord v (f i-a)|+1,?_⟩
    intro w hw
    have t := abs_le.mp (hi w hw)
    omega
  obtain ⟨r,hr⟩ := r
  have high : (atoms v W f a r).card ≤ D := by
    apply le_trans _ hlight
    apply card_le_card
    intro w hw
    obtain ⟨hw,h⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨hw,?_⟩
    by_contra hne
    have hf := hr w hw
    unfold Near at h
    rw [← exp_ord v _ (sub_ne_zero.mpr hne), WithZero.exp_le_exp] at h
    omega
  have low : ∀ j : ℤ, (atoms v W f a j).card ≤ D → -r ≤ j := by
    intro j hj
    by_contra! h
    have e : W ⊆ atoms v W f a j := by
      intro w hw
      refine mem_filter.mpr ⟨hw,?_⟩
      by_contra hh
      have t := (not_near hh).2
      have t' := (hr w hw).1
      omega
    exact (not_lt_of_ge ((card_le_card e).trans hj)) hd
  obtain ⟨n,hn,hn'⟩ := Int.exists_least_of_bdd
    (P := fun j => (atoms v W f a j).card ≤ D) ⟨_,low⟩ ⟨r,high⟩
  exact ⟨n,hn,fun j hj => lt_of_not_ge fun h => (not_lt_of_ge (hn' j h)) hj⟩

/-- Spread of orders lower-bounds the separation between the two
product depths when the median inequalities hold. -/
lemma spread_bound {l h a b j : ℤ} (h₁ : a ≤ b + l)
    (h₂ : b + h ≤ j) : a + (h-l) ≤ j := by omega

theorem parents_list {P : Finset Ω} {j : Ω → ℤ}
    (hf : ∀ u ∈ P, First v W f (f u) D (j u)) :
    ∃ R : Finset F, R.card*(D+1) ≤ W.card ∧
      ∀ u ∈ P, ∃ r ∈ R, Near v (j u-1) r (f u) := by
  apply parent_cover v f (fun u => j u-1)
  intro x hx
  exact (hf x hx).2 _ (by omega)

/-- Observations with the same approximation identify the same thin ball. -/
theorem common_approximation {a : F} (h : First v W f x D n)
    (h' : First v W f y D m) (hx : Near v n a x) (hy : Near v m a y) :
    n=m ∧ atoms v W f x n = atoms v W f y m := by
  have e := first_unique (same_first h (swap hx)) (same_first h' (swap hy))
  subst m
  exact same_index h h' (chain (swap hx) hy)

/-- There is just one output for all admissible inputs yielding
the same observed s,z outside the ratio list. -/
theorem unique_output {R V : Finset F} {g g' i i' j k j' k' : ℤ}
    {s t' y' : F}
    (hz : z ≠ 0) (hs : t=z*(s-y)) (hs' : t'=z*(s-y'))
    (ha : First v W f t D i) (ha' : First v W f t' D i')
    (hg : 0 < g) (hg' : 0 < g')
    (hj : i+g ≤ j) (hj' : i'+g' ≤ j')
    (hk : j ≤ k + ord v z) (hk' : j' ≤ k' + ord v z)
    (hu : ∃ u ∈ R, Near v (j-1) u t)
    (hu' : ∃ u ∈ R, Near v (j'-1) u t')
    (hw : ∃ w ∈ V, Near v (k-1) w y)
    (hw' : ∃ w ∈ V, Near v (k'-1) w y')
    (hbad : ∀ r ∈ centres R V, ¬ Rel v g z r)
    (hbad' : ∀ r ∈ centres R V, ¬ Rel v g' z r) :
    i=i' ∧ atoms v W f t i = atoms v W f t' i' := by
  rcases le_total j j' with h|h
  · exact same_index ha ha'
      (outside_decodes hz hs hs' hg hj h hk hk' hu hu' hw hw' hbad)
  · obtain ⟨e₁,e₂⟩ := same_index ha' ha
      (outside_decodes hz hs' hs hg' hj' h hk' hk hu' hu hw' hw hbad')
    exact ⟨e₁.symm,e₂.symm⟩

end
end LocalSumProduct
