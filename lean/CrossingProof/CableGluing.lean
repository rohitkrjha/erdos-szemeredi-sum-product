import CrossingProof.CableFields
import CrossingProof.CubePaths

/- Chapter 8. §8.5. A supported wiring is either the one all-zero wiring or a consistent set of processor states. The reversal condition makes the second field at one end exactly the neighbor's first field. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

def quietWire (s : Scale) : s.Wiring := ⟨fun _ => quiet s,fun _ _ _ => rfl⟩

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p),by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor,pair_rev]⟩

lemma wire_ne (z : States s) : wire z ≠ quietWire s :=
  fun e => pack_ne _ (congrFun (congrArg Subtype.val e) (fun _ => false))
lemma wire_injective : Function.Injective (wire (s:=s)) := by
  intro x y e
  funext p
  refine (stateCodec s).inj (funext fun k => ?_)
  have r := congrFun (congrFun (congrFun (congrArg Subtype.val e) p) ⟨0,s.L_pos⟩) (index s k)
  simp only [wire,pack,pair_index] at r
  exact r

lemma quiet_agreement (c : s.Wiring)
    (h : ∀ p, c.val p = quiet s ∨ ∃ z, pack z = c.val p)
    (p : s.pid) (e : c.val p = quiet s) : c = quietWire s := by
  refine Subtype.ext (funext (s.neighbor_induct (P:=fun q => c.val q = quiet s) p e ?_))
  intro q d ok
  refine (h _).resolve_right ?_
  rintro ⟨z,hz⟩
  have r := c.property q d (middle s).rev
  rw [ok,← hz,Fin.rev_rev,pack,pair_mark] at r
  exact Bool.false_ne_true r

lemma wire_cases (c : s.Wiring)
    (h : ∀ p, c.val p = quiet s ∨ ∃ z, pack z = c.val p) :
    c = quietWire s ∨ ∃ z, wire z = c := by
  by_cases empty : ∃ p, c.val p = quiet s
  · obtain ⟨p,e⟩ := empty
    exact Or.inl (quiet_agreement c h p e)
  choose r er using fun p => (h p).resolve_left (not_exists.mp empty p)
  let z : States s := fun p => r p none
  refine Or.inr ⟨z,Subtype.ext (funext fun p => ?_)⟩
  change pack (star z p) = _
  rw [← er]
  apply congrArg pack
  funext a
  cases a with
  | none => rfl
  | some d =>
    apply (stateCodec s).inj
    funext j
    have e := c.property p d (index s j).rev
    rw [Fin.rev_rev,← er,← er,pack,pack,pair_other,pair_index] at e
    exact e.symm

def wiringCases : Option (States s) → s.Wiring
  | none => quietWire s
  | some z => wire z

lemma wiringCases_injective : Function.Injective (wiringCases (s:=s)) := by
  rintro (_|u) (_|v) e
  · rfl
  · exact False.elim (wire_ne _ e.symm)
  · exact False.elim (wire_ne _ e)
  · exact congrArg some (wire_injective e)

end SumProductProof.Host

end

