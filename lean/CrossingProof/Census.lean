import CrossingProof.RoundData

/- Chapter 8. §8.3. The contributions seen at the four ports recover the prescribed histogram and its conditional counts. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

open Function Finset
variable {M : ℕ} {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ) (h : Fin M → Header M)

abbrev total := Block.tot (system M Q) G p (h ∘ p)

lemma volume (i) : total G p Q h i none = vol p i := rfl

lemma census (i) (s : DartStat) :
    total G p Q h i (some s) = ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  apply sum_congr rfl
  intro v _
  split
  next e =>
    rw [← e]
    rfl
  rfl

lemma external (i) : total G p Q h i (some none) = degree G p i := by
  simp [census,counts,degree]

lemma earlier (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  rw [census,below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl

lemma equal (i k) : total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census,sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [ite_eq_left];rfl
  exact fun _ _ z => ite_eq_right z

lemma selected (i j s) (A : Fin M → Prop) [DecidablePred A]
    (eq : ∀ t, counts Q i (h i) t (h t) s ↔ t = j ∧ A t) :
    total G p Q h i (some s) = if A j then wt G p i j else 0 := by
  rw [census,sum_eq_single_of_mem j (mem_univ _)]
  · exact if_congr ((eq j).trans (and_iff_right rfl)) rfl rfl
  exact fun t _ z => ite_eq_right fun e => z ((eq t).mp e).1

lemma same (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (agree k)) = if copies (h i) k = own (h j) then wt G p i j else 0 := by
  intro j
  exact selected G p Q h i j (agree k) (fun t => copies (h i) k = own (h t)) (fun _ => Iff.rfl)

lemma allowed (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  intro j
  exact selected G p Q h i j (eligible k)
    (fun t => Before t i (loadOf Q (h t)) (loadOf Q (h i)) ∧ (h t).1 = t) (fun _ => Iff.rfl)

end SumProductProof.Separator.Round

end

