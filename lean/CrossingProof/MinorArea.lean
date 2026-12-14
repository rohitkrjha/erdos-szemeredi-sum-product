import CrossingProof.ReadCirculation

/- Chapter 8. §8.3. Compute the area on all neighbor lists, taking care also of empty rows. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Minor.Rows

variable {I : Type} {s : Finset I} (R : Rows s)

open Euler
variable [Fintype I]

lemma corners (x : R.D → ℚ) (h : flux R.src x = 0) :
    ∃ c : R.D → ℚ, ∀ d, c (R.rot d) - c d = x d := by
  have each (i) : ∃ c : Fin (R.l i).length → ℚ, ∀ j, c (finRotate _ j) - c j = x ⟨i,j⟩ := by
    cases isEmpty_or_nonempty (Fin (R.l i).length) with
    | inl e => exact ⟨0,fun j => isEmptyElim j⟩
    | inr e =>
      let _ := (Classical.choice e).neZero
      obtain ⟨c,hc⟩ := potential_exists _ (R.row x h i)
      exact ⟨c,fun j => by rw [finRotate_apply]; exact hc j⟩
  choose c hc using each
  exact ⟨fun d => c d.1 d.2,fun d => hc _ _⟩

lemma total (x y c : R.D → ℚ) (hy : flux R.src y = 0)
    (g : ∀ d, c (R.rot d) - c d = x d) :
    ∑ i, area ((R.l i).map (pair (R.read x i) (R.read y i))) =
      dot (fun d => 2*c d + x d) y := by
  change _ = ∑ d : R.D, (2*c d + x d)*y d
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  let idx : Fin (R.l i).length → R.D := fun j => ⟨i,j⟩
  have eq : (R.l i).map (pair (R.read x i) (R.read y i)) =
      List.ofFn (pair (x ∘ idx) (y ∘ idx)) := by
    conv_lhs => rw [← List.ofFn_get (R.l i),List.map_ofFn]
    congr 1
    exact funext fun j => Prod.ext (R.read_at x ⟨i,j⟩) (R.read_at y ⟨i,j⟩)
  rw [eq]
  cases isEmpty_or_nonempty (Fin (R.l i).length) with
  | inl e =>
    have z : List.ofFn (pair (x ∘ idx) (y ∘ idx)) = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [List.length_ofFn]
      exact Nat.eq_zero_of_not_pos (fun h => e.false ⟨0,h⟩)
    rw [z]
    simp [area]
  | inr e =>
    let _ := (Classical.choice e).neZero
    refine area_formula (x ∘ idx) (y ∘ idx) (c ∘ idx) ?_ (R.row y hy i)
    intro j
    simpa only [rot,idx,Function.comp_apply,finRotate_apply] using g ⟨i,j⟩

lemma count {k} (degree : ∀ i ∈ s, 2 ≤ (R.l i).length) (h : LowRank R.l k) :
    Fintype.card R.D ≤ 6*(s.card+k) := by
  obtain ⟨test,ht⟩ := h
  rw [← Fintype.card_coe]
  apply euler_bound R.src R.rev R.rot R.inv R.rev_ne (fun d => rfl)
    R.face_ne (R.face_twice degree) (test.comp R.read)
  intro x hx sx tx
  obtain ⟨c,hc⟩ := R.corners x hx
  refine ⟨c,hc,fun y hy sy => ?_⟩
  rw [← R.total _ _ _ hy hc]
  exact ht _ _ (R.skew x sx) (R.skew y sy) (R.balanced _ hx) (R.balanced _ hy) tx

end SumProductProof.Map.Minor.Rows

end

