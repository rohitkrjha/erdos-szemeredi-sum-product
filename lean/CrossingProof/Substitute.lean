import CrossingProof.GlueFlows
import CrossingProof.ExteriorPort

/- Chapter 8. §8.3. All terminal-free substitutions can be done at once. Each new global flow has the same total area and ordered boundary values as an old one. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
noncomputable section
open Classical
namespace SumProductProof.Window

open SumProductProof.Map Function
variable {b : ℕ} {I : Type} {k : I → ℕ} (W : ∀ i, Window b (k i))
  (φ : (Σ i, Fin (k i)) → Σ i, Fin (k i)) (inv : Involutive φ)

variable {W φ inv}
theorem glue_subs [Finite I] {B : ∀ i, Window b (k i)} (h : ∀ i, (W i).Subs (B i))
    (p : (glue W φ inv).Panel (terminals W)) :
    (glue B φ inv).Panel (terminals B) := by
  have each := fun j => same_terminals h (p.each j)
  refine ⟨(glue_preconn_iff ..).mpr ((glue_preconn_iff ..).mp p.preconn),
    each,flip_term B φ inv,?_⟩
  intro r hr u hu
  let z := fun j => u (r j,0)
  obtain ⟨pieces,wires⟩ := (flow_iff B φ inv r each hr u z).mp ⟨hu,rfl⟩
  choose v valid ends equal using fun i => (h i).pull (pieces i)
  let x (d : Dart (Σ i, (W i).V)) := v d.1.1 (d.1.2,d.2)
  have at_wire (s) : x (embedStub W s) = u (embedStub B s) := ends s.1 s.2
  have old := (flow_iff W φ inv p.root p.each p.terminal_root x z).mpr
    ⟨valid,fun s => by rw [at_wire,at_wire,wires]⟩
  have a : totalArea u = totalArea x := by
    let _ := Fintype.ofFinite I
    rw [totalArea_sigma,totalArea_sigma]
    exact Finset.sum_congr rfl fun i _ => (equal i).symm
  rw [a,p.disk x old.1,List.map_ofFn,List.map_ofFn]
  exact congrArg area (congrArg List.ofFn old.2)

end SumProductProof.Window

end

