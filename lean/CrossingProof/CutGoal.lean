import CrossingProof.ClusterEdges

/- Chapter 8. §8.3. A separator has one valid labeling. Counting directed crossings is convenient because the tests run at vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

open Function

structure Cut {V I : Type} (G : Map V) (name key : V → I) (a K : ℕ) : Prop where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card {v // key v = i} ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card V + K*k

structure SepScheme (M a K : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  test : Env (Fin M × alphabet) → Prop
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun v => (n v,c v)) v)
  cut {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n)
    (c : V → alphabet) (hc : ∀ v, test (G.env (fun v => (n v,c v)) v)) :
    Cut G n (key ∘ c) a K

attribute [instance] SepScheme.finite

namespace Separator

structure Led {V I : Type} (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v

lemma Led.base {V I : Type} (G : Map V) (n : V → I) (hn : Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_,fun _ => ⟨_,rfl,rfl⟩⟩
  have a : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  rw [a]

end Separator

end SumProductProof

end

