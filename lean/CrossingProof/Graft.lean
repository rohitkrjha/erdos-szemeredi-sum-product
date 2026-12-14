import CrossingProof.Replacement
import CrossingProof.OrientedBoundary

/- Chapter 8. §8.2. One attachment in an ordered tree. Both graph incidence and the order of the surviving ports are explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch

structure Network (V : Type) where
  graph : Map V
  rule : V → LocalRule

namespace Network
variable {V W : Type}

abbrev States (A : Network V) := ∀ v, (A.rule v).state
abbrev msg (A : Network V) := LocalRule.messages A.rule
def weight (A : Network V) (s : A.States) : ℤ := ∏ᶠ v, (A.rule v).wt (s v)

structure Legal (A : Network V) (l : List (Dart V)) (s : A.States) (x : List Signal) : Prop where
  flip : ∀ d, d ∉ l → A.msg s (A.graph.flip d) = (A.msg s d).swap
  boundary : l.map (A.msg s) = x

def eval (A : Network V) (l : List (Dart V)) (x : List Signal) :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0

structure Good (A : Network V) (l : List (Dart V)) : Prop where
  nodup : l.Nodup
  stub : ∀ d ∈ l, A.graph.flip d = d
  disk : A.graph.Disk l
  tree : A.graph.Tree l
  preconn : A.graph.Preconn

abbrev left : Dart V → Dart (V ⊕ W) := onDart Sum.inl
abbrev right : Dart W → Dart (V ⊕ W) := onDart Sum.inr

lemma left_inj : Function.Injective (left (V:=V) (W:=W)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩; simp [left,onDart]

lemma right_inj : Function.Injective (right (V:=V) (W:=W)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩; simp [right,onDart]

structure Joint (A : Network V) (B : Network W) (l : List (Dart V)) (p : Dart V)
    (r : List (Dart V)) (q : Dart W) (t : List (Dart W)) : Prop where
  a : A.Good (l++p::r)
  b : B.Good (q::t)

namespace Joint
variable {V W : Type} {A : Network V} {B : Network W} {l r : List (Dart V)}
    {p : Dart V} {q : Dart W} {t : List (Dart W)} (j : Joint A B l p r q t)

def legs (_ : Joint A B l p r q t) := l.map (@left V W) ++ t.map right ++ r.map left

def switch (_ : Joint A B l p r q t) : Dart (V ⊕ W) → Dart (V ⊕ W)
  | (.inl x,i) => if (x,i) = p then right q else left (A.graph.flip (x,i))
  | (.inr x,i) => if (x,i) = q then left p else right (B.graph.flip (x,i))

lemma cases_dart {P : Dart (V ⊕ W) → Prop}
    (ha : ∀ d, P (left d)) (hb : ∀ d, P (right d)) : ∀ d, P d
  | (.inl x,i) => ha (x,i)
  | (.inr x,i) => hb (x,i)

lemma switch_left (d : Dart V) :
    j.switch (left d) = if d = p then right q else left (A.graph.flip d) := rfl
lemma switch_right (d : Dart W) :
    j.switch (right d) = if d = q then left p else right (B.graph.flip d) := rfl

lemma invol : Function.Involutive j.switch := by
  have e : ∀ d, A.graph.flip d = p ↔ d = p := by
    intro d
    exact ⟨fun h => A.graph.involutive.injective (h.trans (j.a.stub p (by simp)).symm),
      fun h => h.symm ▸ j.a.stub p (by simp)⟩
  have f : ∀ d, B.graph.flip d = q ↔ d = q := by
    intro d
    exact ⟨fun h => B.graph.involutive.injective (h.trans (j.b.stub q (by simp)).symm),
      fun h => h.symm ▸ j.b.stub q (by simp)⟩
  apply cases_dart
  · intro d
    by_cases hd : d = p <;> simp [switch_left,switch_right,hd,e]
  intro d
  by_cases hd : d = q <;> simp [switch_left,switch_right,hd,f]

def graft : Network (V ⊕ W) := ⟨⟨j.switch,j.invol⟩,Sum.elim A.rule B.rule⟩

lemma flip_left (d : Dart V) :
    j.graft.graph.flip (left d) = if d = p then right q else left (A.graph.flip d) := rfl
lemma flip_right (d : Dart W) :
    j.graft.graph.flip (right d) = if d = q then left p else right (B.graph.flip d) := rfl

lemma tree : j.graft.graph.Tree j.legs :=
  .insert j.a.tree j.b.tree (j.a.stub _ (by simp)) (j.b.stub _ (by simp)) j.flip_left j.flip_right

lemma small {k : ℕ} (ha : ∀ x, (A.rule x).Small k) (hb : ∀ x, (B.rule x).Small k) :
    ∀ x, (j.graft.rule x).Small k
  | .inl x => ha x
  | .inr x => hb x

end Joint
end Network

end SumProductProof.Patch

end

