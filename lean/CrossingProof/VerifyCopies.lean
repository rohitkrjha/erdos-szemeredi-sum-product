import CrossingProof.Census

/- Chapter 8. §8.3. A nonempty sampled position has at least one matching edge, forcing its two reported priority fields. At zero degree use the part's own fields. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

open Function Finset
variable {M : ℕ} {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ) (h : Fin M → Header M)

lemma copy_iff (i k) (t : targetsOf (h i) = targets G p i) :
    CopyCheck (h i) k (degree G p i) (total G p Q h i (some (agree k))) ↔
      copies (h i) k = own (h (targets G p i k)) := by
  rw [CopyCheck,same,t]
  by_cases e : degree G p i = 0
  · have ownKey : targets G p i k = i := (quantile_spec (wt G p i) i k).1 e
    simp [e,ownKey]
  have mass : 0 < wt G p i (targets G p i k) := quantile_pos (wt G p i) i k e
  by_cases matchData : copies (h i) k = own (h (targets G p i k)) <;> simp [matchData,e,mass]

lemma elig_iff (i k)
    (key : targetsOf (h i) = targets G p i)
    (cap : ∀ j, loadOf Q (h j) = load G p Q j) :
    Heavy Q (loadOf Q (h i)) (total G p Q h i (some (eligible k))) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
  rw [allowed,key,cap,cap,Ok,← and_assoc]
  split
  next a => exact (and_iff_right a).symm
  next a => simp [a,Heavy]

end SumProductProof.Separator.Round

end

