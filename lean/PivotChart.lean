import PivotEnergy

/- A linear system in fresh slope parameters, with one common residual modulus.
The covered coordinates themselves store slope, modulus and free residual variables. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
namespace PivotChart
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittGrading PivotEnergy

variable {ι H Q R A B K : Type} {p n s b : ℕ}

structure Chart (ι H Q : Type) where
  row : H ↪ ι
  pivot : Option Q ↪ H
  col : H → Q → Option ι
  outside : ∀ i j k, col i j = some k → k ∉ Set.range row
  diag : ι → ℕ
  unit : ∀ j k, (col (pivot j) k).elim 0 diag = if j = some k then 1 else 0

variable (c : Chart ι H Q)
def key := c.row (c.pivot none)
def label (j : Q) := c.row (c.pivot (some j))
def entry [Zero R] (v : ι → R) (i : H) (j : Q) := (c.col i j).elim 0 v

def edit (v : ι → R) (w : H → R) := Function.extend c.row w v
def aux (v : ι → R) (j : Q) := v (label c j)
def residual [Zero R] [One R] (v : ι → R) (i : H) :=
  if i = c.pivot none then 1 else if i ∈ Set.range c.pivot then 0 else v (c.row i)

variable [Fintype Q] [CommRing A] [CommRing B]

def linear (v : ι → A) (u : Q → A) (i : H) := ∑ j, entry c v i j * u j

def fill (v : ι → A) (u : Q → A) (g : A) (y : H → A) :=
  edit c v (fun i => linear c v u i + g*y i)

def simplify (v : ι → A) := fill c v (aux c v) (v (key c)) (residual c v)

def free [Fintype H] := univ.image c.row \ univ.image (c.row ∘ c.pivot)

omit [Fintype Q] in
lemma inside (v : ι → R) (w : H → R) (i : H) : edit c v w (c.row i) = w i :=
  c.row.injective.extend_apply _ _ _

omit [Fintype Q] in
lemma untouched (v : ι → R) (w : H → R) {k : ι} (hk : k ∉ Set.range c.row) :
    edit c v w k = v k := Function.extend_apply' _ _ _ hk

omit [Fintype Q] in
lemma stable [Zero R] (v : ι → R) (w : H → R) (i : H) (j : Q) :
    entry c (edit c v w) i j = entry c v i j := by
  unfold entry
  cases he : c.col i j with
  | none => rfl
  | some k => exact untouched c _ _ (c.outside i j k he)

omit [Fintype Q] in
lemma map_entry (φ : A →+* B) (v : ι → A) (i : H) (j : Q) :
    φ (entry c v i j) = entry c (φ ∘ v) i j := by
  unfold entry
  cases c.col i j <;> simp

lemma map_linear (φ : A →+* B) (v : ι → A) (u : Q → A) (i : H) :
    φ (linear c v u i) = linear c (φ ∘ v) (φ ∘ u) i := by
  simp only [linear,map_sum,map_mul,map_entry,Function.comp_apply]

lemma map_fill (φ : A →+* B) (v : ι → A) (u : Q → A) (g : A) (y : H → A) :
    φ ∘ fill c v u g y = fill c (φ ∘ v) (φ ∘ u) (φ g) (φ ∘ y) := by
  funext k
  by_cases h : k ∈ Set.range c.row
  · obtain ⟨i,rfl⟩ := h
    simp only [Function.comp_apply,fill,inside,map_add,map_mul,map_linear]
  simp only [Function.comp_apply,fill,untouched c _ _ h]

lemma map_simplify (φ : A →+* B) (v : ι → A) :
    φ ∘ simplify c v = simplify c (φ ∘ v) := by
  have he : φ ∘ residual c v = residual c (φ ∘ v) := by
    funext i
    unfold residual
    simp [apply_ite φ]
  rw [simplify,map_fill,he]
  rfl

variable [Fintype H]

lemma free_card :
    (free c).card = Fintype.card H - (Fintype.card Q + 1) := by
  have hsub : univ.image (c.row ∘ c.pivot) ⊆ univ.image c.row := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨_,mem_univ (c.pivot i),rfl⟩
  rw [free,card_sdiff_of_subset hsub,card_image_of_injective _ c.row.injective,
    card_image_of_injective _ (c.row.injective.comp c.pivot.injective),
    card_univ,card_univ,Fintype.card_option]

lemma free_off {k : ι} (hk : k ∉ Set.range c.row) : score (key c) (free c) k = 0 := by
  have h0 : k ∉ free c := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_sdiff.mp h).1
    exact hk ⟨i,hi⟩
  have h1 : k ≠ key c := fun he => hk ⟨_,he.symm⟩
  simp [score,h0,h1]

lemma key_score : score (key c) (free c) (key c) = -1 := by
  have h : key c ∉ free c := fun hh => (mem_sdiff.mp hh).2
    (mem_image.mpr ⟨none,mem_univ _,rfl⟩)
  simp [score,h]

lemma label_score (j : Q) : score (key c) (free c) (label c j) = 0 := by
  have h : label c j ∉ free c := fun hh => (mem_sdiff.mp hh).2
    (mem_image.mpr ⟨some j,mem_univ _,rfl⟩)
  have he : label c j ≠ key c := fun h => by
    have hh := c.pivot.injective (c.row.injective h)
    contradiction
  simp [score,h,he]

variable [Field K] [Fact p.Prime] [CharP K p] [Infinite K]
def transform (p s : ℕ) (K : Type) [Field K] [Fact p.Prime] : Transform ι p s K :=
  simplify c (WittGrading.vars p (s+1) K)

omit [Fintype H] in
lemma bound (u : ι → ℤ) (a r t : ℤ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hV : ∀ k ∉ Set.range c.row, u k ≤ a)
    (hS : ∀ j, u (label c j) ≤ a)
    (hY : ∀ i, u (c.row i) ≤ r)
    (hG : u (key c) + r ≤ a+a) (l : ι) :
    Gr (place u t p) (a+a) t (transform c p s K l) := by
  let v : ι → WP p (s+1) (SlotCounts.Slot ι s) K := WittGrading.vars p (s+1) K
  have hb (i : ι) : Gr (place u t p) (u i) t (v i) := Gr.indet i
  have hL (i : H) (j : Q) : Gr (place u t p) a t (entry c v i j) := by
    unfold entry
    cases he : c.col i j with
    | none => exact Gr.zero p (s+1) _ a t
    | some k => exact (hb k).mono (hV _ (c.outside i j k he))
  have hR (i : H) : Gr (place u t p) r t (residual c v i) := by
    unfold residual
    split
    · exact (Gr.one p (s+1) _ _).mono hr
    split
    · exact Gr.zero p (s+1) _ _ _
    exact (hb _).mono (hY i)
  unfold transform simplify fill
  by_cases h : l ∈ Set.range c.row
  · obtain ⟨i,rfl⟩ := h
    rw [inside]
    refine Gr.add ?_ (((hb (key c)).mul (hR i) ht).mono hG) ht
    apply Gr.sum _ ht
    intro j _
    exact (hL i j).mul ((hb _).mono (hS j)) ht
  rw [untouched _ _ _ h]
  exact (hb l).mono ((hV l h).trans (by omega))

lemma feasible (hk : 8*b+16 + (Fintype.card Q + 1) ≤ Fintype.card H) :
    Feasible p b (key c) (free c) (transform c p s K) := by
  refine ⟨by rw [free_card]; omega,?_,?_,?_⟩
  · exact bound c (fun _ => 1) 1 1 0 (by decide) (by decide) (by decide) (by simp)
      (by simp) (by simp) (by decide)
  · exact bound c (fun _ => 0) 0 0 1 (by decide) (by decide) (by decide) (by simp)
      (by simp) (by simp) (by decide)
  refine bound c (score (key c) (free c)) 0 1 0 (by decide) (by decide) (by decide)
    (fun _ h => (free_off c h).le) (fun i => (label_score c i).le) ?_
    (by rw [key_score]; decide)
  intro i
  unfold score
  split <;> split <;> decide
end
end PivotChart
