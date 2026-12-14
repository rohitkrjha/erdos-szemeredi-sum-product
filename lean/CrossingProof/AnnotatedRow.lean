import CrossingProof.JobRecovery
import CrossingProof.ParallelBandBound
import CrossingProof.AssemblyEdges
import CrossingProof.CutGoal

/- Chapter 8. §8.6. An annotated row gives the local stamped record and partition certificate, as well as the four claimed neighboring colors and their return ports. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

variable {s : Scale} {M R K : ℕ}

structure Annotation (B : Library s) (M R K : ℕ) where
  scheme : SepScheme M R K
  name : B.Row ↪ Fin M

namespace Annotation
variable {B : Library s} (P : Annotation B M R K)

abbrev Color := B.Row × P.scheme.alphabet
def label (z : P.Color) := (P.name z.1,z.2)
def legal (e : Env P.Color) :=
  B.check (e.map Prod.fst) ∧ P.scheme.test (e.map P.label)

abbrev Row := {e // P.legal e}
def plain (r : P.Row) : B.Row := r.val.self.1
def key (r : P.Row) : Fin M := P.scheme.key r.val.self.2
abbrev wire (r : P.Row) := r.val.sock
def erase (m : Multiset P.Row) := m.map P.plain
def Sound (x : s.Input) (m : Multiset P.Row) := Bal P.wire m ∧ B.Checks x (P.erase m)

variable {V : Type} {P} {G : Map V} {f : V → P.Row}
lemma env_eq (m : G.Match (onPorts P.wire f)) (v) :
    (f v).val = G.env (fun u => (f u).val.self) v :=
  (Map.match_env (e:=fun w => (f w).val)).mp m v

lemma layout (m : G.Match (onPorts P.wire f)) : B.Layout G (P.plain ∘ f) := by
  intro v
  have h := (f v).property.1
  rw [env_eq m v,Map.env_map] at h
  exact h

lemma valid_labels (m : G.Match (onPorts P.wire f)) (v) :
    P.scheme.test (G.env (fun z => (P.name (P.plain (f z)),(f z).val.self.2)) v) := by
  have h := (f v).property.2
  rw [env_eq m v,Map.env_map] at h
  exact h

lemma extract {x : s.Input} {m : Multiset P.Row} (h : P.Sound x m) :
    ∃ t : B.Job x, B.rows t = P.erase m ∧ B.accepted t := by
  obtain ⟨V,fin,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨g,mg⟩ := bal_tab.mp h.1
  have c := h.2
  rw [erase,Multiset.map_tab] at c
  let T : B.Trace x V := ⟨g,P.plain ∘ f,layout mg,c.marks⟩
  have eq : B.rows T.job = P.erase (Multiset.tab f) := by
    rw [T.recovered,erase,Multiset.map_tab]
    rfl
  refine ⟨T.job,eq,(B.gate _).mp ?_⟩
  rw [eq]
  exact h.2.gate
end Annotation

end SumProductProof.First

end

