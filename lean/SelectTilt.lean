import TwoOrientations
import LineSample

/- The two sign choices preserve all reflected losses. At least
one of the four sign combinations gives the required saving. -/
set_option autoImplicit false
set_option maxHeartbeats 735000
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E} {g t b : ℝ}

lemma turn_y (u v : E) (h t : ℝ) : excess u (-v) h t = excess u v h t := by
  rw [excess,excess,smul_neg,sub_neg_eq_add,← sub_eq_add_neg,add_comm]

lemma turn_both (u v : E) (h t : ℝ) : excess (-u) (-v) h t = excess u v h t := by
  rw [excess,excess,smul_neg,smul_neg,← neg_add,neg_sub_neg,norm_neg,norm_sub_rev]

lemma Sample.flipped (s : Sample u v g t b) : Sample u (-v) g t b := by
  refine ⟨s.unit,by rw [norm_neg,s.axis],s.positive,s.limit,?_,?_,?_⟩ <;>
    rw [turn_y]
  exacts [s.low,s.far,s.saving]

lemma Sample.reversed (s : Sample u v g t b) : Sample (-u) (-v) g t b := by
  refine ⟨by rw [norm_neg,s.unit],by rw [norm_neg,s.axis],s.positive,s.limit,?_,?_,?_⟩ <;>
    rw [turn_both]
  exacts [s.low,s.far,s.saving]

lemma reach_sum (hu : ‖u‖ = 1) (v : E) (g t : ℝ) :
    excess u v 2 t ≤ reach u v g t + reach u (-v) g t := by
  have h := nonneg hu v (1+g) t
  unfold reach excess at *
  rw [smul_neg,sub_neg_eq_add,← sub_eq_add_neg]
  linarith only [h]

lemma orient {A : Source} {x y : A.E} (s : Sample x y g t b) (hg : 1 ≤ g) :
    ∃ u v : A.E, Sample u v g t b ∧ b/20 ≤ profit A u v g t := by
  by_contra! he
  linarith only [he _ _ s,he _ _ s.reversed,he _ _ s.flipped,he _ _ s.flipped.reversed,
    reach_sum s.unit y g t,reflected (A:=A) s.unit y hg t,reflected (A:=A) s.unit (-y) hg t,
    s.saving]

end
end Ledger.Bend
