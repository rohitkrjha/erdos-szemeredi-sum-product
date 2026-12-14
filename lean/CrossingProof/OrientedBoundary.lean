import CrossingProof.Boundary

/- Chapter 8. §8.2. Relabeling vertices preserves all boundary data. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

variable {V W : Type} {G : Map V} {l : List (Dart V)}

theorem totalArea_comp [Finite V] [Finite W] (e : V ≃ W) (u : Dart W → Plane) :
    totalArea (u ∘ onDart e) = totalArea u := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [totalArea_eq,totalArea_eq]
  exact e.sum_comp (vertexArea u)

theorem flow_rename_iff {B : Type} [AddCommGroup B] (e : V ≃ W) (u : Dart W → B) :
    (G.rename e).Flow (l.map (onDart e)) u ↔ G.Flow l (u ∘ onDart e) := by
  let f : Dart V ≃ Dart W := e.prodCongr (Equiv.refl _)
  have k (d : Dart V) : (G.rename e).flip (f d) = f (G.flip d) := G.rename_flip_apply e d
  change (G.rename e).Flow (l.map f) u ↔ G.Flow l (u ∘ f)
  constructor
  · intro h
    refine ⟨fun v => h.sum (e v),fun d hd => ?_⟩
    rw [Function.comp_apply,← k]
    exact h.neg _ (by simpa using hd)
  intro h
  constructor
  · intro y
    obtain ⟨v,rfl⟩ := e.surjective y
    exact h.sum v
  intro d hd
  obtain ⟨x,rfl⟩ := f.surjective d
  rw [k]
  exact h.neg x (fun a => hd (List.mem_map_of_mem a))

theorem Disk.rename [Finite V] [Finite W] (h : G.Disk l) (e : V ≃ W) :
    (G.rename e).Disk (l.map (onDart e)) := by
  intro u k
  rw [List.map_map,← totalArea_comp e u]
  exact h _ ((flow_rename_iff e u).mp k)

end SumProductProof.Map

end

