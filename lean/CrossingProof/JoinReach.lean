import CrossingProof.JoinParts
import CrossingProof.Boundary

/- Chapter 8. §8.3. Connected components of a union of connected parts depend only on the wiring. Total area is additive over the vertex partition. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

open Function
variable {I : Type} {V B : I → Type} (G : ∀ i, Map (V i))
  (stub : ∀ i, B i → Dart (V i)) (inj : ∀ i, Injective (stub i))
  (fixed : ∀ i s, (G i).flip (stub i s) = stub i s) (φ : Sigma B → Sigma B)
  (inv : Involutive φ)

local notation "J" => join G stub inj fixed φ inv

lemma join_inner (i) {v w} (h : (G i).Reach v w) : (J).Reach ⟨i,v⟩ ⟨i,w⟩ := by
  refine h.map (Sigma.mk i) ?_
  intro d
  by_cases a : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := a
    rw [fixed i s]
  have e := (J).reach_flip (embedDart i d)
  rw [join_flip_other _ _ _ _ _ _ i d a] at e
  exact e

def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ x, (φ ⟨i,x⟩).1 = j

lemma wire_step (d : Dart (Sigma V)) : WiringReach φ d.1.1 ((J).flip d).1.1 := by
  revert d
  refine stub_cases stub ?_ ?_
  · intro s
    rw [join_flip_stub]
    exact .tail .refl ⟨s.2,rfl⟩
  · intro i d e
    rw [join_flip_other _ _ _ _ _ _ _ _ e]
    exact .refl

lemma join_reach_iff (conn : ∀ i, (G i).Preconn) (x y : Sigma V) :
    (J).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  · intro h
    exact h.induct (P:=fun z => WiringReach φ x.1 z.1) .refl fun z p ih =>
      Relation.ReflTransGen.trans ih (wire_step _ _ _ _ _ _ (z,p))
  obtain ⟨i,y⟩ := y
  change WiringReach φ x.1 i → _
  intro h
  induction h with
  | refl => exact join_inner _ _ _ _ _ _ x.1 (conn _ _ y)
  | @tail i j g e ih =>
    obtain ⟨s,rfl⟩ := e
    have a := (J).reach_flip (embedStub stub ⟨i,s⟩)
    rw [join_flip_stub] at a
    exact ((ih _).trans a).trans (join_inner _ _ _ _ _ _ _ (conn _ _ _))

lemma join_preconn_iff [∀ i, Nonempty (V i)] (conn : ∀ i, (G i).Preconn) :
    (J).Preconn ↔ ∀ i j, WiringReach φ i j := by
  constructor
  · intro hg i j
    exact (join_reach_iff _ _ _ _ _ _ conn _ _).mp
      (hg ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩)
  exact fun g x y => (join_reach_iff _ _ _ _ _ _ conn x y).mpr (g _ _)

lemma totalArea_sigma [Fintype I] [∀ i, Finite (V i)] (u : Dart (Sigma V) → Plane) :
    totalArea u = ∑ i, totalArea (u ∘ embedDart i) := by
  let _ : ∀ i, Fintype (V i) := fun _ => Fintype.ofFinite _
  simp only [totalArea_eq]
  exact Fintype.sum_sigma _

end SumProductProof.Map

end

