import CrossingProof.PageEdges
import CrossingProof.Panel

/- Chapter 8. §8.6. A closed flow restricts to the panel with every header port zero. The two local cable words are negative reversals of one another. -/
set_option autoImplicit false
set_option maxHeartbeats 1510000
noncomputable section
open Classical
namespace SumProductProof.First.Library.Pages

open Map
variable {s : Scale} {B : Library s} {x : s.Input} {t : B.Job x} (P : B.Pages t)

abbrev terminalEnd (p) (i : Fin s.ports) : Dart (P.V p) := ((P.disk p).root i,0)
def evalAt (u : Dart (Sigma P.V) → Plane) (p : s.pid) (i : Fin s.ports) : Plane := u (embedDart p (P.terminalEnd p i))

variable {P} {u : Dart (Sigma P.V) → Plane} (hu : P.graph.Flow [] u)
include hu

lemma restricted (p) :
    (P.G p).Flow (List.ofFn (P.terminalEnd p)) (u ∘ embedDart p) := by
  refine ⟨fun v => hu.sum ⟨p,v⟩,?_⟩
  intro d hd
  have free : d ∉ Set.range (P.plug p) := by
    rintro ⟨⟨a,j⟩,rfl⟩
    exact hd (List.mem_ofFn.mpr ⟨s.socket a j,rfl⟩)
  exact (congrArg u (P.stay p d free)).symm.trans (hu.neg _ (by simp))

lemma zero_head (p k) : P.evalAt u p (s.slotH k) = 0 := by
  have free : P.terminalEnd p (s.slotH k) ∉ Set.range (P.plug p) := by
    rintro ⟨⟨a,j⟩,eq⟩
    have e : s.socket a j = s.slotH k := (P.disk p).root_injective (congrArg Prod.fst eq)
    have v := congrArg Fin.val e
    simp only [Scale.socket,Scale.slotH,Fin.val_natAdd,Fin.val_castAdd] at v
    omega
  refine hu.closed (d:=embedDart p (P.terminalEnd p (s.slotH k))) ?_
  rw [P.stay _ _ free,(P.disk p).flip_root]

lemma band_end (p a j) :
    P.evalAt u (s.neighbor p a) (s.socket a j.rev) = -P.evalAt u p (s.socket a j) := by
  exact (congrArg u (P.flip p a j)).symm.trans (hu.neg _ (by simp))

end SumProductProof.First.Library.Pages

end

