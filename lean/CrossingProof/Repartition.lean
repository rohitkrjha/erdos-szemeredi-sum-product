import CrossingProof.ProfileCheck
import CrossingProof.PartitionLayer
import CrossingProof.ExactRefinement

/- Chapter 8. §8.4. Projection back to the old records reads just the state. Level, terminal, contributions, and the bit agree by its defining profile constraint. -/
set_option autoImplicit false
set_option maxHeartbeats 1360000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable [Finite D]

def deck : CutDeck b D rate K where
  R := p.Tile
  terminal := p.terminal
  bit r := (p.data r).2.1
  pos := U.pos
  K := Dart p.Label
  sock := p.sock
  charge r d := ((p.data r).2.2.2 d).val
  heat r := (p.data r).2.2.1.val
  rule := p.rule
  cheap _ s := U.cheap s.val
  Id := Fin n
  name := p.name
  part := p.part
  peer k := p.sep.key k.1.2.2
  own _ _ := rfl
  sound ne _ _ h a := (p.sound h ne a).1
  guarantee := by
    intro _ _ _ _ v _ h
    obtain ⟨_,i,a,_⟩ := p.sound h (v.nonempty rfl) v.roots.le
    exact ⟨i,a⟩

def proj : p.deck.full.toKnit.Proj U.toKnit where
  forget r := r.2.1
  terminal r := congrArg Prod.fst r.2.2
  bit r := congrArg (fun a => a.2.1) r.2.2
  charge r := congrArg (fun a d => (a.2.2.2 d).val) r.2.2
  heat r := congrArg (fun a => a.2.2.1.val) r.2.2
  compatible h := p.same.mpr (Socket.pair_swap.mp h).2

lemma full_ext {r s : p.deck.full.R} (i : r.1 = s.1) (e : p.proj.forget r = p.proj.forget s) :
    r = s := by
  rcases r with ⟨r,x⟩
  rcases s with ⟨s,y⟩
  change r = s at i
  subst s
  exact congrArg (Sigma.mk r) (Subtype.ext e)

end SumProductProof.Grammar.Reset

end

