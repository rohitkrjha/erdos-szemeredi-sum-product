import CrossingProof.VerifyCopies
import CrossingProof.GreedyStars

/- Chapter 8. §8.3. The independent local tally tests force exactly the block sizes, degrees, quantiles and priority-ordered greedy rule. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

open Function Finset
variable {M : ℕ} {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ) (h : Fin M → Header M)

lemma solution_iff :
    Block.Solution (system M Q) G p h ↔
      (∀ i, (own (h i)).1.val = vol p i) ∧
      (∀ i, (own (h i)).2.val = degree G p i) ∧
      (∀ i, targetsOf (h i) = targets G p i) ∧
      (∀ i k, copies (h i) k = own (h (targets G p i k))) ∧
      Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check,volume,external,earlier,equal,forall_and]
  refine and_congr_right fun size => and_congr_right fun deg => ?_
  have pos (i) : (∀ k, Hit i k (own (h i)).2.val (targetsOf (h i) k)
      (below (wt G p i) (targetsOf (h i) k)) (wt G p i (targetsOf (h i) k))) ↔
      targetsOf (h i) = targets G p i := by
    rw [funext_iff,deg]
    exact forall_congr' fun k => hit_iff _ _ _ _
  simp only [pos]
  refine and_congr_right fun key => ?_
  simp only [deg,copy_iff G p Q h _ _ (key _)]
  refine and_congr_right fun rep => ?_
  have cap j : loadOf Q (h j) = load G p Q j := by
    rw [loadOf,priority,size,deg];rfl
  have code i : priority Q ∘ copies (h i) = load G p Q ∘ targets G p i := by
    funext k
    rw [comp_apply,rep]
    exact cap _
  unfold Rule
  apply forall_congr'
  intro i
  rw [code,key]
  have e : (fun k => Heavy Q (loadOf Q (h i)) (total G p Q h i (some (eligible k)))) =
      (fun k => Ok G p Q (fun j => (h j).1) i (targets G p i k)) :=
    funext fun k => propext (elig_iff G p Q h i k (key i) cap)
  rw [e]

end SumProductProof.Separator.Round

end

