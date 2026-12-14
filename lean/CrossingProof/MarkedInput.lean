import CrossingProof.LocalLinks
import CrossingProof.StampTotals
import CrossingProof.Rearrange

/- Chapter 8. §8.6. The header fields are guessed locally. The external input checks force one root in each address fiber and its exact input bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1480000
noncomputable section
open Classical
namespace SumProductProof.First.Library

variable {s : Scale} (B : Library s)

structure Trace (x : s.Input) (V : Type) [Finite V] where
  G : Map V
  f : V → B.Row
  links : B.Layout G f
  marks : B.marked (Multiset.tab f) = markAll x

namespace Trace
variable {B} {x : s.Input} {V : Type} [Finite V] (t : B.Trace x V)

abbrev Part (p : s.pid) := {v // (t.f v).1.1 = p}
abbrev tile (p : s.pid) (v : t.Part p) := (t.f v.val).2
abbrev hdr (p : s.pid) (v : t.Part p) := (t.f v.val).1
abbrev block (p : s.pid) := t.G.induce (fun v => (t.f v).1.1 = p)
abbrev Starts := {v // B.first (t.f v).2}

lemma starts :
    ∃ e : t.Starts ≃ s.pid, ∀ v, B.identity (t.f v.val) = (e v,x (e v)) := by
  have h := t.marks
  rw [marked,roots,Multiset.filter_tab,Multiset.map_tab] at h
  exact Multiset.tab_eq_iff.mp h

lemma start_bit {p} (v : t.Part p) (h : B.first (t.tile p v)) : (t.hdr p v).2.1 = x p := by
  obtain ⟨e,k⟩ := t.starts
  have z := k ⟨v.val,h⟩
  have he : e ⟨v.val,h⟩ = p := (congrArg Prod.fst z).symm.trans v.property
  exact (congrArg Prod.snd z).trans (congrArg x he)

lemma root (p : s.pid) : ∃! v : t.Part p, B.first (t.tile p v) := by
  obtain ⟨e,k⟩ := t.starts
  obtain ⟨v,rfl⟩ := e.surjective p
  refine ⟨⟨v.val,congrArg Prod.fst (k v)⟩,v.property,?_⟩
  intro w hw
  have a : e ⟨w.val,hw⟩ = e v := (congrArg Prod.fst (k ⟨w.val,hw⟩)).symm.trans w.property
  exact Subtype.ext (congrArg (fun z : t.Starts => z.val) (e.injective a))

lemma one (p : s.pid) : B.L.roots (Multiset.tab (t.tile p)) = 1 := by
  rw [Knit.roots,Multiset.map_tab,Multiset.count_tab,Nat.card_eq_one_iff_unique]
  obtain ⟨v,h,u⟩ := t.root p
  exact ⟨⟨fun a b => Subtype.ext ((u _ a.property).trans (u _ b.property).symm)⟩,⟨⟨v,h⟩⟩⟩
end Trace

end SumProductProof.First.Library

end

