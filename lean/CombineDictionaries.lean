import PriceDescent

/- Chapter 7. Combine the finite dictionaries and size constants for a finite family of choices. -/
set_option autoImplicit false
set_option maxHeartbeats 1780000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

lemma assemble {I : Type*} [Finite I] (H : I → Graded S)
    (h : ∀ j, Rated (H j) C (tax g)) : ∃ K, Rated K C (tax g) ∧ ∀ j, H j ⊆ K := by
  let _ := Fintype.ofFinite I
  refine ⟨Finset.univ.biUnion H,fun a ha => ?_,fun j a ha => ?_⟩
  · obtain ⟨j,_,e⟩ := Finset.mem_biUnion.mp ha
    exact h j a e
  exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ha⟩

lemma uniform {I : Type*} [Finite I] (f : I → ℝ) : ∃ b : ℝ, ∀ j, f j ≤ b := by
  obtain ⟨b,h⟩ := (Set.finite_range f).bddAbove
  exact ⟨b,fun j => h (Set.mem_range_self j)⟩

lemma exp_bound {I : Type*} [Finite I] (f : I → ℝ) : ∃ b : ℝ, ∀ j, |f j| ≤ exp b := by
  obtain ⟨b,h⟩ := uniform (fun i => |f i|)
  exact ⟨b,fun i => (h i).trans (by linarith [Real.add_one_le_exp b])⟩

lemma gather {I : Type*} [Finite I] (u : I → Graded S → ℝ → Prop)
    (h : ∀ j, ∃ H, Rated H C (tax g) ∧ ∃ b, u j H b)
    (he : ∀ j H b H' b', u j H b → H ⊆ H' → b ≤ b' → u j H' b') :
    ∃ H, Rated H C (tax g) ∧ ∃ b, ∀ j, u j H b := by
  choose H p b t using h
  obtain ⟨K,e,v⟩ := assemble H p
  obtain ⟨a,ha⟩ := uniform b
  exact ⟨K,e,a,fun i => he i _ _ _ _ (t i) (v i) (ha i)⟩

end Ledger.Lift

end

