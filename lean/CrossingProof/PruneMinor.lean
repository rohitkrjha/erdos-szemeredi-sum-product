import CrossingProof.ClusterEdges

/- Chapter 8. §8.3. Deleting an isolated vertex or a vertex with at most one distinct neighbor costs at most two directed arcs. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map

open Finset
variable {V I : Type} {s : Finset I} (G : Map V) (p : V → I)

lemma arc_erase [DecidableEq I] {i j} (h : ∀ a, (i,a) ∈ G.arcs p s → a = j) :
    (G.arcs p s).card ≤ (G.arcs p (s.erase i)).card + 2 := by
  let pair : Finset (I × I) := {(i,j),(j,i)}
  have sub : G.arcs p s ⊆ G.arcs p (s.erase i) ∪ pair := by
    rintro ⟨a,b⟩ e
    by_cases hi : a = i
    · subst a
      exact mem_union_right _ (by simp [pair,h b e])
    by_cases hj : b = i
    · subst b
      exact mem_union_right _ (by simp [pair,h a (G.arc_swap p e)])
    obtain ⟨x,y,z⟩ := (G.mem_arcs p ..).mp e
    exact mem_union_left _ ((G.mem_arcs p ..).mpr
      ⟨mem_erase.mpr ⟨hi,x⟩,mem_erase.mpr ⟨hj,y⟩,z⟩)
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add_left
  exact (card_insert_le (i,j) {(j,i)}).trans (by simp)

lemma little_neighbor {i : I} (l : List I) (h : (∀ j, j ∈ l ↔ (i,j) ∈ G.arcs p s))
    (b : ¬2 ≤ l.length) : ∃ j, ∀ a, (i,a) ∈ G.arcs p s → a = j := by
  cases l with
  | nil => exact ⟨i,fun a t => by simpa using (h a).mpr t⟩
  | cons j l =>
    have e : l = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at b;omega)
    exact ⟨j,fun a t => by simpa [e] using (h a).mpr t⟩

end SumProductProof.Map

end

