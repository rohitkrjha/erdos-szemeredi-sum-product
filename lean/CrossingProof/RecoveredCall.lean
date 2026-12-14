import CrossingProof.Reassemble

/- Chapter 8. §8.6. Read each cable at its two roots. Local comparisons imply reversal of bits and equality of pins. Connectedness then propagates the latter to every address. -/
set_option autoImplicit false
set_option maxHeartbeats 1580000
noncomputable section
open Classical
namespace SumProductProof.First.Library.Trace

variable {s : Scale} {B : Library s} {x : s.Input} {V : Type} [Finite V] (t : B.Trace x V)

abbrev endAt (p : s.pid) (i : Fin s.ports) := (t.full p).2.root i
def bits (p : s.pid) (i : Fin s.ports) := B.L.bit (t.tile p (t.endAt p i))
def cables (p : s.pid) : s.Cables := fun a j => t.bits p (s.socket a j)

lemma bits_eq (p i) (v : t.Part p) (h : B.L.terminal (t.tile p v) = some i) :
    B.L.bit (t.tile p v) = t.bits p i :=
  congrArg (fun w => B.L.bit (t.tile p w)) ((t.full p).2.eq_root h)

lemma next (p : s.pid) (a : Fin s.L) (j : Fin s.n) :
    t.cables p a j = t.cables (s.neighbor p a) a j.rev ∧
      (t.header p).2.2 = (t.header (s.neighbor p a)).2.2 := by
  let v := t.endAt p (s.socket a j)
  let d : Dart V := (v.val,0)
  let w := (t.G.flip d).1
  have wire_v : B.wire (B.strip (onDart t.f d)) a j :=
    ⟨rfl,(t.full p).2.terminal_root _⟩
  obtain ⟨obj,hb,hn,hp⟩ := (t.edge d).across wire_v
  have hw : (t.f w).1.1 = s.neighbor p a := hn.trans (congrArg (s.neighbor · a) v.property)
  let z : t.Part (s.neighbor p a) := ⟨w,hw⟩
  refine ⟨hb.trans (t.bits_eq _ _ z obj.2),?_⟩
  rw [← t.head_eq p v,← t.head_eq _ z]
  exact hp.symm

lemma common_pin (p) : (t.header p).2.2 = (t.header s.zeroID).2.2 := by
  refine s.neighbor_induct (P:=fun q => (t.header q).2.2 = (t.header s.zeroID).2.2)
    s.zeroID rfl ?_ p
  intro q a h
  exact (t.next q a ⟨0,s.B_pos peak⟩).2.symm.trans h

def setting : s.Setting :=
  ((t.header s.zeroID).2.2,⟨t.cables,fun p a j => (t.next p a j).1⟩)

lemma stamp_eq (p) (v : t.Part p) : t.hdr p v = head x t.setting p := by
  rw [t.head_eq]
  exact Prod.ext (t.head_address p) (Prod.ext (t.head_input p) (t.common_pin p))

end SumProductProof.First.Library.Trace

end

