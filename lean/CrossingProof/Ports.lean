import Mathlib

/- Chapter 8. §8.2. We use the four-port convention of OpenAI's Diagonal/Map and PatchLocal. A fixed half-edge is a free port. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

abbrev Port := Fin 4
abbrev Dart (V : Type) := V × Port
variable {V W I : Type}

abbrev onDart (f : V → W) (x : Dart V) : Dart W := (f x.1,x.2)

@[ext] structure Map (V : Type) where
  flip : Dart V → Dart V
  involutive : Function.Involutive flip

namespace Map

variable {G : Map V} {u v z : V}

@[simp] theorem flip_flip (G : Map V) (d : Dart V) : G.flip (G.flip d) = d :=
  G.involutive _

def Adj (G : Map V) (x y : V) : Prop := ∃ i, (G.flip (x,i)).1 = y
def Reach (G : Map V) := Relation.ReflTransGen G.Adj
def Preconn (G : Map V) : Prop := ∀ x y, G.Reach x y

theorem adj_flip (G : Map V) (d : Dart V) : G.Adj d.1 (G.flip d).1 := ⟨d.2,rfl⟩

theorem Adj.symm (h : G.Adj u v) : G.Adj v u := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨(G.flip (u,i)).2,congrArg Prod.fst (G.involutive (u,i))⟩

@[refl] theorem Reach.refl (v : V) : G.Reach v v := Relation.ReflTransGen.refl
@[simp] theorem reach_refl (G : Map V) (v : V) : G.Reach v v := .refl v

theorem Adj.reach (h : G.Adj u v) : G.Reach u v := Relation.ReflTransGen.single h
theorem reach_flip (G : Map V) (x : Dart V) : G.Reach x.1 (G.flip x).1 := (G.adj_flip x).reach

@[trans] theorem Reach.trans (h : G.Reach u v) (k : G.Reach v z) : G.Reach u z :=
  Relation.ReflTransGen.trans h k

theorem Reach.induct (h : G.Reach u v) {P : V → Prop} (hu : P u)
    (step : ∀ y i, P y → P (G.flip (y,i)).1) : P v := by
  induction h with
  | refl => exact hu
  | tail _ e ih => obtain ⟨i,rfl⟩ := e; exact step _ i ih

@[symm] theorem Reach.symm (h : G.Reach u v) : G.Reach v u := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact e.symm.reach.trans ih

theorem Reach.map (h : G.Reach u v) {H : Map W} (f : V → W)
    (hf : ∀ d, H.Reach (f d.1) (f (G.flip d).1)) : H.Reach (f u) (f v) := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => obtain ⟨i,rfl⟩ := e; exact ih.trans (hf (_,i))

def rename (G : Map V) (e : V ≃ W) : Map W :=
  ⟨fun d => onDart e (G.flip (onDart e.symm d)),fun d => by simp [onDart]⟩

theorem rename_flip (G : Map V) (e : V ≃ W) (d : Dart W) :
    (G.rename e).flip d = onDart e (G.flip (onDart e.symm d)) := rfl

theorem rename_flip_apply (G : Map V) (e : V ≃ W) (d : Dart V) :
    (G.rename e).flip (e d.1,d.2) = onDart e (G.flip d) := by
  simp [rename_flip,onDart]

theorem Preconn.rename (h : G.Preconn) (e : V ≃ W) : (G.rename e).Preconn := by
  intro x y
  have t := (h (e.symm x) (e.symm y)).map (H:=G.rename e) e (by
    intro d
    have a := (G.rename e).reach_flip (e d.1,d.2)
    rw [rename_flip_apply G e d] at a
    exact a)
  simpa using t

end Map

end SumProductProof

end

