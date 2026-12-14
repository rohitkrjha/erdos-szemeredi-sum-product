import CrossingProof.Ports

/- Chapter 8. §8.3. At radius one a test sees each neighbor together with the return port. Vertex labels can be changed pointwise. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {V W α β : Type}

@[ext] structure Env (α : Type) where
  self : α
  nbr : Port → α × Port

namespace Env

def map (f : α → β) (e : Env α) : Env β := ⟨f e.self,onDart f ∘ e.nbr⟩

@[simp] lemma self_map (f : α → β) (e : Env α) : (e.map f).self = f e.self := rfl
@[simp] lemma nbr_map (f : α → β) (e : Env α) (i) :
    (e.map f).nbr i = (f (e.nbr i).1,(e.nbr i).2) := rfl

def equiv : Env α ≃ α × (Port → α × Port) where
  toFun e := (e.self,e.nbr)
  invFun e := ⟨e.1,e.2⟩

instance [Finite α] : Finite (Env α) := Finite.of_equiv _ equiv.symm

lemma card : Nat.card (Env α) = Nat.card α * (Nat.card α * 4)^4 := by
  rw [Nat.card_congr equiv,Nat.card_prod,Nat.card_fun,Nat.card_prod,Nat.card_fin]

end Env

namespace Map

variable (G : Map V) (l : V → α) (v : V)

def env : Env α := ⟨l v,fun i => onDart l (G.flip (v,i))⟩

@[simp] lemma env_self : (G.env l v).self = l v := rfl
@[simp] lemma env_nbr (i) : (G.env l v).nbr i =
    (l (G.flip (v,i)).1,(G.flip (v,i)).2) := rfl
lemma env_map (f : α → β) (x : V) :
    (G.env l x).map f = G.env (fun v => f (l v)) x := rfl

lemma rename_env (e : V ≃ W) (L : W → α) (x : V) :
    (G.rename e).env L (e x) = G.env (L ∘ e) x := by
  ext <;> simp [rename_flip,onDart]

lemma Reach.const {G : Map V} {x y} (a : G.Reach x y)
    (f : V → α) (e : ∀ d, f d.1 = f (G.flip d).1) : f x = f y :=
  a.induct (P := fun z => f x = f z) rfl fun v i h => h.trans (e (v,i))

end Map

end SumProductProof

end

