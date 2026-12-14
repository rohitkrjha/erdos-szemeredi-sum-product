import CrossingProof.BlockLoad

/- Chapter 8. §8.3. Every attached part reaches its center inside the merged part. The center's previous leader still carries its name. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

lemma Step.dart (s : Step G p Q f) {i} (h : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := dart_of_pos (s.heavy i h).1

lemma Step.to_center (s : Step G p Q f) (hp : G.Part p) {i}
    (v : {v // f (p v) = i}) :
    ∃ u : {v // f (p v) = i}, (G.induce (fun x => f (p x) = i)).Reach v u ∧ p u = i := by
  by_cases e : f (p v) = p v
  · exact ⟨v,.refl _,e.symm.trans v.property⟩
  obtain ⟨d,hd,_,endpt⟩ := s.dart e
  let r x := f (p x) = i
  have inc : ∀ x, p x = p v → r x := fun _ k => (congrArg f k).trans v.property
  let x : Subtype r := ⟨d.1,inc d.1 hd⟩
  have path : (G.induce r).Reach v x := Map.flood (hp _) inc rfl hd
  have e' : r (G.flip d).1 := (congrArg f endpt).trans ((s.idem _).trans v.property)
  have edge := (G.induce r).reach_flip (x,d.2)
  rw [G.induce_flip_of_pos r (x,d.2) e'] at edge
  exact ⟨_,path.trans edge,endpt.trans v.property⟩

lemma Step.led (s : Step G p Q f) (a : Led G n p) : Led G n (fun v => f (p v)) := by
  constructor
  · intro i v w
    obtain ⟨x,px,ex⟩ := s.to_center a.part v
    obtain ⟨y,py,ey⟩ := s.to_center a.part w
    have incl : ∀ z, p z = i → f (p z) = i :=
      fun _ h => (congrArg f (h.trans ex.symm)).trans x.property
    exact px.trans ((Map.flood (a.part i) incl ex ey).trans py.symm)
  intro v
  obtain ⟨u,_,eu⟩ := s.to_center a.part (i := f (p v)) ⟨v,rfl⟩
  obtain ⟨x,h,h'⟩ := a.leader u
  exact ⟨x,(congrArg f (h.trans eu)).trans (s.idem _),h'.trans eu⟩

end SumProductProof.Separator

end

