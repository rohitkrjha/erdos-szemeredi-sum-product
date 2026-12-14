import CrossingProof.MergeSize

/- Chapter 8. §8.3. An attaching edge vanishes in both directions. Distinct nontrivial attachments never charge each other in a two-cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

lemma cross_merge (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) = ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [← sum_degree]
  simp_rw [degree_merge]
  rw [sum_comm]
  simp

lemma Step.removed (a : Step G p Q f) :
    G.cross (fun v => f (p v)) + 2 * (∑ i, wt G p i (f i)) ≤ G.cross p := by
  let attach (i j) := if j = f i then wt G p i j else 0
  have row : (∑ i, ∑ j, attach i j) = ∑ i, wt G p i (f i) := by simp [attach]
  have col : (∑ i, ∑ j, attach j i) = ∑ i, wt G p i (f i) := by rw [sum_comm,row]
  rw [cross_merge,two_mul,← row]
  conv_lhs => rhs;rhs;rw [row,← col]
  rw [← sum_add_distrib,← sum_add_distrib,← sum_degree]
  refine sum_le_sum fun i _ => ?_
  unfold degree
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases e : i = j
  · simp [attach,e,wt]
  dsimp [attach]
  rw [wt_symm G p j i]
  by_cases h : j = f i
  · have d : i ≠ f j := by rw [h,a.idem,← h];exact e
    rw [ite_eq_left h,ite_eq_right d,ite_eq_right (not_ne_iff.mpr (by rw [h,a.idem]))]
    omega
  rw [ite_eq_right h]
  by_cases g : i = f j
  · rw [ite_eq_left g,ite_eq_right (not_ne_iff.mpr (by rw [g,a.idem]))]
    omega
  rw [ite_eq_right g]
  split <;> omega

end SumProductProof.Separator

end

