import CrossingProof.SquarePorts

/- Chapter 8. §8.2. Introduce the four side constraints on the enlarged state space and attach four local factors. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon.Spot

open Crossing
variable {N w s k : ℕ} {P : Polygon N w s}
variable (j : P.Spot k) (t : Term k)

abbrev Extra := P.Ω.prod (j.aux t)
abbrev New := Joint w s (j.Extra t)
def old (z : (j.New t).el) : P.All.el := (z.1,z.2.1)
def legs (z : (j.New t).el) : Tuple t := z.2.2

lemma proj : Preserves (j.old t) := fun _ _ _ => rfl

lemma local_legs :
    Local j.q.a (fun z => (j.legs t z).1) ∧
    Local j.q.b (fun z => (j.legs t z).2.1) ∧
    Local j.q.c (fun z => (j.legs t z).2.2.1) ∧
    Local j.q.d (fun z => (j.legs t z).2.2.2) :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩

def updated (z : (j.New t).el) := P.g (j.old t z) * j.weight t (j.old t z) (j.legs t z)

lemma sep : Separable (j.updated t) := by
  obtain ⟨a,b,c,d⟩ := j.local_legs t
  have h := j.proj t
  let f₁ := ((j.la.pull h).pair a).post (fun r => t.t₁ r.1 r.2.1 r.2.2)
  let f₂ := ((j.lb.pull h).pair b).post (fun r => t.t₂ r.1 r.2.1 r.2.2)
  let f₃ := ((j.lc.pull h).pair c).post (fun r => t.t₃ r.1 r.2.1 r.2.2)
  let f₄ := ((j.ld.pull h).pair d).post (fun r => t.t₄ r.1 r.2.1 r.2.2)
  exact (P.sep.pull h).mul (((f₁.separable.mul f₂.separable).mul f₃.separable).mul f₄.separable)

lemma sides :
    ∃ W : Web N (j.New t),
      (∀ z, W.Ok z ↔ j.core.Ok (j.old t z) ∧ linked t (j.legs t z)) ∧
      ∀ f, W.cost f = j.core.cost f + (t.u*j.q.horiz f + t.v*j.q.vert f) := by
  obtain ⟨a,b,c,d⟩ := j.local_legs t
  let top : Strand (j.New t) j.q.e12 := ⟨t.u,_,_,a.post Prod.fst,b.post Prod.fst⟩
  let bot : Strand (j.New t) j.q.e34 := ⟨t.u,_,_,c.post Prod.fst,d.post Prod.fst⟩
  let side : Strand (j.New t) j.q.e23 := ⟨t.v,_,_,b.post Prod.snd,c.post Prod.snd⟩
  let last : Strand (j.New t) j.q.e14 := ⟨t.v,_,_,a.post Prod.snd,d.post Prod.snd⟩
  obtain ⟨U,a₁,c₁⟩ := (j.core.pull (j.proj t)).add top
  obtain ⟨V,a₂,c₂⟩ := U.add bot
  obtain ⟨T,a₃,c₃⟩ := V.add side
  obtain ⟨W,a₄,c₄⟩ := T.add last
  refine ⟨W,?_,?_⟩
  · intro z
    simp only [a₄,a₃,a₂,a₁,Web.ok_pull,and_assoc]
    rfl
  intro f
  rw [c₄,c₃,c₂,c₁,Web.cost_pull]
  simp only [top,bot,side,last,Quad.horiz,Quad.vert,mul_add,add_assoc]

end SumProductProof.Patch.Polygon.Spot

end

