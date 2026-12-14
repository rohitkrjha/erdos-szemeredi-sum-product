import CrossingProof.Ports

/- Chapter 8. §8.3. Internal ports remain paired. An edge leaving a block becomes a fixed port. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V I : Type} (G : Map V)

def induce (p : V → Prop) : Map (Subtype p) where
  flip d := if h : p (G.flip (d.1,d.2)).1 then
      (⟨(G.flip (d.1,d.2)).1,h⟩,(G.flip (d.1,d.2)).2)
    else d
  involutive := by
    rintro ⟨⟨x,hx⟩,i⟩
    by_cases h : p (G.flip (x,i)).1 <;> simp [h,hx]

lemma induce_flip_of_pos (p : V → Prop) (d : Dart (Subtype p))
    (h : p (G.flip (d.1,d.2)).1) :
    (G.induce p).flip d = (⟨(G.flip (d.1,d.2)).1,h⟩,(G.flip (d.1,d.2)).2) := by
  simp [induce,h]

lemma induce_flip_of_neg (p : V → Prop) (d : Dart (Subtype p))
    (h : ¬p (G.flip (d.1,d.2)).1) : (G.induce p).flip d = d := by simp [induce,h]

def Part (p : V → I) := ∀ i, (G.induce (p · = i)).Preconn

lemma flood {G : Map V} {p q : V → Prop} (a : (G.induce p).Preconn)
    (h : ∀ v, p v → q v) {x y : Subtype q} (hx : p x) (hy : p y) :
    (G.induce q).Reach x y := by
  let f : Subtype p → Subtype q := fun x => ⟨x,h _ x.property⟩
  refine (a ⟨x,hx⟩ ⟨y,hy⟩).map f ?_
  intro d
  by_cases e : p (G.flip (d.1,d.2)).1
  · rw [G.induce_flip_of_pos p d e]
    have edge := (G.induce q).reach_flip (f d.1,d.2)
    rw [G.induce_flip_of_pos q _ (h _ e)] at edge
    exact edge
  rw [G.induce_flip_of_neg p d e]

end SumProductProof.Map

end

