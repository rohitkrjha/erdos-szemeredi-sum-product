import CrossingProof.ClusterEdges

/- Chapter 8. §8.3. Choose the same physical edge in both directions when discarding parallel edges. The two ends are ordered by an arbitrary numbering. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Minor

variable {V I : Type} [Fintype I] (G : Map V) (p : V → I) (s : Finset I)

lemma representatives :
    ∃ use : Dart V → Prop,
      (∀ d, use d → (p d.1,p (G.flip d).1) ∈ G.arcs p s) ∧
      (∀ d, use d → use (G.flip d)) ∧
      (∀ i j, (i,j) ∈ G.arcs p s →
        ∃! d, use d ∧ p d.1 = i ∧ p (G.flip d).1 = j) := by
  let E := G.arcs p s
  have pick (z : E) : ∃ d, p d.1 = z.val.1 ∧ p (G.flip d).1 = z.val.2 :=
    ((G.mem_arcs p s z.val).mp z.property).2.2.2
  choose w a b using pick
  let rev (z : E) : E := ⟨z.val.swap,G.arc_swap p z.property⟩
  let ord := Fintype.equivFin I
  let r (z : E) := if ord z.val.1 < ord z.val.2 then w z else G.flip (w (rev z))
  have src (z) : p (r z).1 = z.val.1 := by
    unfold r
    split
    · exact a _
    exact b (rev z)
  have sym (z) : G.flip (r z) = r (rev z) := by
    have ne := ord.injective.ne (((G.mem_arcs p s z.val).mp z.property).2.2.1)
    have rr : rev (rev z) = z := rfl
    unfold r
    rcases lt_or_gt_of_ne ne with h|h
    · rw [ite_eq_left h,ite_eq_right (show ¬ord (rev z).val.1 < ord (rev z).val.2
        from h.not_gt),rr]
    rw [ite_eq_right h.not_gt,G.flip_flip,ite_eq_left (show
      ord (rev z).val.1 < ord (rev z).val.2 from h)]
  have tgt (z) : p (G.flip (r z)).1 = z.val.2 := by rw [sym,src];rfl
  refine ⟨fun d => d ∈ Set.range r,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    rw [tgt,src]
    exact z.property
  · rintro _ ⟨z,rfl⟩
    exact ⟨rev z,(sym z).symm⟩
  intro i j h
  let z : E := ⟨(i,j),h⟩
  refine ⟨r z,⟨⟨z,rfl⟩,src z,tgt z⟩,?_⟩
  rintro _ ⟨⟨u,rfl⟩,hu,ku⟩
  rw [src] at hu
  rw [tgt] at ku
  exact congrArg r (Subtype.ext (Prod.ext hu ku))

end SumProductProof.Map.Minor

end

