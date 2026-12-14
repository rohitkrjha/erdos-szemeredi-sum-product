import CrossingProof.MinorFlow

/- Chapter 8. §8.3. The number of linear tests for the signed area does not increase on taking the chosen simple minor. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Minor

variable {V I : Type} {G : Map V} {p : V → I} {s : Finset I}

variable [Fintype I]

def LowRank (l : I → List I) (k : ℕ) : Prop :=
  ∃ t : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ x y : I → I → ℚ,
    Skew x → Skew y → Balanced l x → Balanced l y → t x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0

lemma Drawing.total [Fintype V] (D : Drawing G p s) (x y)
    (a : Balanced D.word x) (b : Balanced D.word y) :
    ∑ i, area ((D.word i).map (pair (x i) (y i))) =
      totalArea (pair (D.lift x) (D.lift y)) := by
  rw [totalArea_eq,← Fintype.sum_fiberwise p]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = totalArea (pair (D.part i x) (D.part i y)) := by
      rw [word,List.map_map]
      exact ((D.routes i).areas _ _ (D.bal a i) (D.bal b i)).symm
    _ = totalArea ((pair (D.lift x) (D.lift y)) ∘ (@down V I p i)) := by
      congr 1
      funext d
      simp only [Function.comp_apply,pair,D.restrict]
    _ = _ := totalArea_eq _

lemma contraction [Finite V] {k : ℕ} (h : G.Limited k) (p : V → I) (hp : G.Part p)
    (s : Finset I) : ∃ l : I → List I, (∀ i, (l i).Nodup) ∧
      (∀ i j, j ∈ l i ↔ (i,j) ∈ G.arcs p s) ∧ LowRank l k := by
  let _ := Fintype.ofFinite V
  obtain ⟨D⟩ := draw hp s
  obtain ⟨t,ht⟩ := h
  refine ⟨D.word,D.nod,D.hits,t.comp D.lift,?_⟩
  intro x y sx sy a b z
  rw [D.total x y a b]
  exact ht _ ((D.flow sx a).pair (D.flow sy b)) z

end SumProductProof.Map.Minor

end

