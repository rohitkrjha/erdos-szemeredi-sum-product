import CrossingProof.Representative
import CrossingProof.RouteBoundary

/- Chapter 8. §8.3. Contract each connected part to its list of neighbors, in the order supplied by routing. There are no repeated neighbors. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Minor

variable {V I : Type} {G : Map V} {p : V → I} {s : Finset I}

abbrev Block (p : V → I) (i : I) := {v // p v = i}
abbrev sub (G : Map V) (p : V → I) (i) := G.induce (p · = i)
abbrev down {i : I} (d : Dart (Block p i)) : Dart V := onDart Subtype.val d
abbrev ends (G : Map V) (p : V → I) (i) (d : Dart (Block p i)) := p (G.flip (down d)).1

structure Drawing (G : Map V) (p : V → I) (s : Finset I) where
  use : Dart V → Prop
  opp : ∀ d, use d → use (G.flip d)
  b : ∀ i, List (Dart (Block p i))
  mem : ∀ i d, d ∈ b i ↔ use (down d)
  routes : ∀ i, (sub G p i).Routing (b i)
  nod : ∀ i, ((b i).map (ends G p i)).Nodup
  hits : ∀ i j, j ∈ (b i).map (ends G p i) ↔ (i,j) ∈ G.arcs p s

lemma draw [Finite V] [Fintype I] (hp : G.Part p) (s : Finset I) :
    Nonempty (Drawing G p s) := by
  obtain ⟨use,ha,opp,unique⟩ := representatives G p s
  have src i (d : Dart (Block p i)) : p (down d).1 = i := d.1.property
  have arc i (d : Dart (Block p i)) (h : use (down d)) :
      (i,ends G p i d) ∈ G.arcs p s := by
    have a := ha _ h
    rw [src] at a
    exact a
  have fixed i (d : Dart (Block p i)) (h : use (down d)) : (sub G p i).flip d = d :=
    G.induce_flip_of_neg _ _ ((G.mem_arcs p ..).mp (arc i d h)).2.2.1.symm
  choose b nb mem R using fun i =>
    exists_routing (hp i) (fun d => use (down d)) (fixed i)
  refine ⟨⟨use,opp,b,mem,fun i => (R i).some,?_,?_⟩⟩
  · intro i
    apply (nb i).map_on
    intro d hd e he eq
    have u := (mem i d).mp hd
    have same := (unique _ _ (arc _ _ u)).unique
      (show use (down d) ∧ _ from ⟨u,src _ d,rfl⟩)
      (show use (down e) ∧ _ from ⟨(mem i e).mp he,src _ e,eq.symm⟩)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun a : Dart V => a.2) same)
  intro i j
  constructor
  · intro a
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp a
    exact arc _ _ ((mem _ _).mp hd)
  intro a
  obtain ⟨d,⟨u,t,e⟩,_⟩ := unique i j a
  exact List.mem_map.mpr ⟨(⟨d.1,t⟩,d.2),(mem i _).mpr u,e⟩

end SumProductProof.Map.Minor

end

