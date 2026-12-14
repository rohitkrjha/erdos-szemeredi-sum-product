import Mathlib

/- Integer arrays on finitely many coordinates. Every site observes a
partition of the indices. We specify finite support even when the set
of available sites is infinite. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y Z J K : Type}

/-- The equivalence classes describe the information that is local to a site.
Every compatible selection of local coordinates can be assembled. -/
structure Board (S X : Type) where
  rel : S → X → X → Prop
  laws : ∀ s, Equivalence (rel s)
  detect : ∀ {x y}, (∀ s, rel s x y) → x = y
  choose : X → ∀ u : S → X, ∃ x, ∀ s, rel s x (u s)
  bounded : ∃ D : Finset S, ∀ s, s ∉ D → ∀ x y, rel s x y

namespace Board
variable (B : Board S X) (C : Board S Y)

@[ext] theorem ext {B C : Board S X} (h : ∀ s x y, B.rel s x y ↔ C.rel s x y) : B = C := by
  have eq : B.rel = C.rel := by funext s x y; exact propext (h s x y)
  cases B; cases C; congr

@[simp, refl] theorem refl (s : S) (x : X) : B.rel s x x := (B.laws s).refl _
theorem symm {s : S} {x y : X} : B.rel s x y → B.rel s y x := (B.laws s).symm
theorem trans {s : S} {x y z : X} : B.rel s x y → B.rel s y z → B.rel s x z :=
  (B.laws s).trans

def supp := {s | ∃ x y, ¬B.rel s x y}

theorem finite_supp : B.supp.Finite := by
  obtain ⟨D,hD⟩ := B.bounded
  exact D.finite_toSet.subset fun s ⟨x,y,h⟩ => Classical.byContradiction fun hs => h (hD s hs x y)

theorem outside {s : S} (hs : s ∉ B.supp) (x y : X) : B.rel s x y :=
  Classical.byContradiction fun h => hs ⟨x,y,h⟩

def Local (f : X → Y) := ∀ s, ∀ ⦃x y⦄, B.rel s x y → C.rel s (f x) (f y)
def At (s : S) (u : X → Y) := ∀ x y, B.rel s x y → u x = u y

def atom (s : S) (X : Type) : Board S X where
  rel t x y := t = s → x = y
  laws _ := ⟨fun _ _ => rfl,fun h e => (h e).symm,fun h k e => (h e).trans (k e)⟩
  detect h := h s rfl
  choose _ u := ⟨u s,by rintro t rfl; rfl⟩
  bounded := ⟨{s},by intro t ht _ _ h; exact (ht (Finset.mem_singleton.mpr h)).elim⟩

def prod : Board S (X × Y) where
  rel s x y := B.rel s x.1 y.1 ∧ C.rel s x.2 y.2
  laws s := ⟨fun _ => ⟨B.refl s _,C.refl s _⟩,fun h => ⟨B.symm h.1,C.symm h.2⟩,
    fun h k => ⟨B.trans h.1 k.1,C.trans h.2 k.2⟩⟩
  detect h := Prod.ext (B.detect fun s => (h s).left) (C.detect fun s => (h s).right)
  choose x u := by
    obtain ⟨a,ha⟩ := B.choose x.1 (Prod.fst ∘ u)
    obtain ⟨b,hb⟩ := C.choose x.2 (Prod.snd ∘ u)
    exact ⟨(a,b),fun s => ⟨ha s,hb s⟩⟩
  bounded := by
    obtain ⟨D,hD⟩ := B.bounded
    obtain ⟨E,hE⟩ := C.bounded
    exact ⟨D ∪ E,fun s h x y =>
      ⟨hD s (mt (Finset.mem_union_left E) h) _ _,hE s (mt (Finset.mem_union_right D) h) _ _⟩⟩

def many (J : Type) [Finite J] (B : J → Board S X) : Board S (J → X) where
  rel s x y := ∀ i, (B i).rel s (x i) (y i)
  laws s := ⟨fun _ i => (B i).refl s _,fun h i => (B i).symm (h i),
    fun h k i => (B i).trans (h i) (k i)⟩
  detect h := funext fun i => (B i).detect fun s => h s i
  choose x u := by
    choose a ha using fun i => (B i).choose (x i) (fun s => u s i)
    exact ⟨a,fun s i => ha i s⟩
  bounded := by
    let _ := Fintype.ofFinite J
    choose D hD using fun i => (B i).bounded
    exact ⟨Finset.univ.biUnion D,fun s hs x y i =>
      hD i s (fun h => hs (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)) _ _⟩

abbrev pow (n : ℕ) := many (Fin n) fun _ => B
abbrev wire (s t : S) (X : Type) := (atom s X).prod (atom t X)
abbrev shared [Finite J] (u : J → S) (X : Type) := many J fun i => atom (u i) X

def map (f : S → R) : Board R X where
  rel t x y := ∀ s, f s = t → B.rel s x y
  laws _ := ⟨fun x s _ => B.refl s x,fun h s e => B.symm (h s e),
    fun h k s e => B.trans (h s e) (k s e)⟩
  detect h := B.detect fun s => h (f s) s rfl
  choose x u := by
    obtain ⟨a,ha⟩ := B.choose x (u ∘ f)
    exact ⟨a,by rintro t s rfl; exact ha s⟩
  bounded := by
    obtain ⟨D,hD⟩ := B.bounded
    exact ⟨D.image f,fun _ ht x y s h => hD s (fun hs =>
      ht (Finset.mem_image.mpr ⟨s,hs,h⟩)) x y⟩

@[simp] lemma rel_atom (s t : S) (x y : X) : (atom s X).rel t x y ↔ (t = s → x = y) :=
  Iff.rfl
@[simp] lemma rel_prod (s : S) (x y : X × Y) : (B.prod C).rel s x y ↔
    B.rel s x.1 y.1 ∧ C.rel s x.2 y.2 := Iff.rfl
@[simp] lemma rel_many [Finite J] (D : J → Board S X) (s : S) (x y : J → X) :
    (many J D).rel s x y ↔ ∀ i, (D i).rel s (x i) (y i) := Iff.rfl
@[simp] lemma rel_map (f : S → R) (t : R) (x y : X) :
    (B.map f).rel t x y ↔ ∀ s, f s = t → B.rel s x y := Iff.rfl

lemma supp_atom (s : S) (X : Type) : (atom s X).supp ⊆ {s} := by
  rintro t ⟨x,y,h⟩
  exact (not_imp.mp h).1

lemma supp_prod : (B.prod C).supp ⊆ B.supp ∪ C.supp := by
  rintro s ⟨x,y,h⟩
  by_contra hs
  exact h ⟨B.outside (fun i => hs (.inl i)) _ _,C.outside (fun i => hs (.inr i)) _ _⟩

lemma supp_pow (n : ℕ) : (B.pow n).supp ⊆ B.supp := by
  rintro s ⟨f,g,h⟩
  exact Classical.byContradiction fun hs => h fun i => B.outside hs _ _

end Board
def tmul [Mul K] (u : X → K) (v : Y → K) (x : X × Y) := u x.1 * v x.2
def tpow [CommMonoid K] (u : X → K) (n : ℕ) (x : Fin n → X) := ∏ i, u (x i)

@[simp] lemma tmul_apply [Mul K] (u : X → K) (v : Y → K) (x : X × Y) :
    tmul u v x = u x.1 * v x.2 := rfl
@[simp] lemma tpow_apply [CommMonoid K] (u : X → K) (n : ℕ) (x : Fin n → X) :
    tpow u n x = ∏ i, u (x i) := rfl

def wire (X K : Type) [Zero K] [One K] (x : X × X) : K := if x.1 = x.2 then 1 else 0
def shared (J X K : Type) [Zero K] [One K] (x : J → X) : K :=
  if ∀ i j, x i = x j then 1 else 0

end
end Ledger
