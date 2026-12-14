import CrossingProof.OrientedBoundary
import CrossingProof.Panel

/- Chapter 8. §8.3. Transport the open-lift and panel predicates under a bijection of vertices, retaining the numbering of the boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

open Function
variable {V W : Type} {G : Map V} {b k : ℕ} {terminal : V → Option (Fin b)}

variable [Finite V] [Finite W] {l : List (Dart V)}

lemma OpenLift.rename (h : G.OpenLift l) (e : V ≃ W) :
    (G.rename e).OpenLift (l.map (onDart e)) := by
  intro x hx hs
  obtain ⟨u,hu,eq,area⟩ := h x (by simpa using hx) hs
  let v := u ∘ onDart e.symm
  have cancel : v ∘ onDart e = u := by funext d; simp [v,onDart]
  refine ⟨v,?_,?_,(totalArea_comp e.symm u).trans area⟩
  · rwa [flow_rename_iff,cancel]
  rwa [List.map_map,cancel]

lemma Panel.rename (h : G.Panel terminal) (e : V ≃ W) :
    (G.rename e).Panel (terminal ∘ e.symm) := by
  refine ⟨h.preconn.rename e,?_,?_,?_⟩
  · intro i
    refine ⟨e (h.root i),by simp [h.terminal_root],?_⟩
    intro w hw
    exact (e.apply_symm_apply w).symm.trans (congrArg e (h.eq_root (v:=e.symm w) hw))
  · intro w hw
    have a := h.stub (e.symm w) hw
    simp [rename_flip,onDart,a]
  intro r hr
  have t := (h.disk_of (e.symm ∘ r) hr).rename e
  simpa [List.map_ofFn,comp_def,onDart] using t

end SumProductProof.Map

end

