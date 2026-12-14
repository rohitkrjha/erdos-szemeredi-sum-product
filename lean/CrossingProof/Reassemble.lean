import CrossingProof.MarkedInput
import CrossingProof.Subgraph

/- Chapter 8. §8.6. Removing inter-processor links leaves legal internal sockets. The single-root rule now gives connectedness, uniqueness of ports and a common stamp on each component. -/
set_option autoImplicit false
set_option maxHeartbeats 1580000
noncomputable section
open Classical
namespace SumProductProof.First.Library.Trace

variable {s : Scale} {B : Library s} {x : s.Input} {V : Type} [Finite V] (t : B.Trace x V)

lemma edge (d : Dart V) : B.Link (onDart t.f d) (onDart t.f (t.G.flip d)) :=
  (t.links d.1).2 d.2

lemma internal (p : s.pid) (d : Dart (t.Part p)) :
    B.joinable (onDart (t.tile p) d) (onDart (t.tile p) ((t.block p).flip d)) ∧
      t.hdr p ((t.block p).flip d).1 = t.hdr p d.1 := by
  let a : Dart V := (d.1.val,d.2)
  have here : (t.f a.1).1.1 = p := d.1.property
  rcases t.edge a with ⟨⟨u,_⟩,eq⟩ | ⟨i,⟨u,_⟩,eq,_⟩
  · have inside : (t.f (t.G.flip a).1).1.1 = p := (congrArg Prod.fst eq).trans here
    rw [Map.induce_flip_of_pos _ _ _ inside]
    exact ⟨u,eq⟩
  have outside : (t.f (t.G.flip a).1).1.1 ≠ p := fun e =>
    neither _ _ (eq.symm.trans (e.trans here.symm))
  rw [Map.induce_flip_of_neg _ _ _ outside]
  exact ⟨u,rfl⟩

lemma matched (p) : (t.block p).Match (onPorts B.L.sock (t.tile p)) :=
  fun d => (t.internal p d).1

lemma full (p) : Function.Injective (onPorts B.L.sock (t.tile p)) ∧
    (t.block p).Panel (B.L.terminal ∘ t.tile p) := by
  obtain ⟨v,_⟩ := (t.root p).exists
  exact B.L.sound ⟨v⟩ _ _ (t.matched p) (t.one p).le

lemma common (p) (v w : t.Part p) : t.hdr p v = t.hdr p w :=
  ((t.full p).2.preconn v w).const _ (fun d => (t.internal p d).2.symm)

def header (p : s.pid) : s.Header := t.hdr p (t.root p).exists.choose

lemma head_eq (p) (v : t.Part p) : t.hdr p v = t.header p := t.common p v _
lemma head_address (p) : (t.header p).1 = p := (t.root p).exists.choose.property
lemma head_input (p) : (t.header p).2.1 = x p :=
  t.start_bit _ (t.root p).exists.choose_spec

end SumProductProof.First.Library.Trace

end

