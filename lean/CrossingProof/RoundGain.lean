import CrossingProof.LayerBound
import CrossingProof.EdgesRemoved

/- Chapter 8. §8.3. In Q-scaled directed counts, the ratio is at most 99/100 plus the explicit size and genus corrections. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

lemma Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    500*(Q*G.cross (fun v => f (p v))) ≤ 495*(Q*G.cross p) + Nat.card V + 2*(m*k) := by
  let c (i j) := if f i = i ∧ f j = j then Q*wt G p i j else 0
  let u (i j) := if f i = i then 0 else Q*wt G p i j
  have main : Q*G.cross p ≤ (∑ i, ∑ j, c i j) + 2*(∑ i, ∑ j, u i j) := by
    rw [two_mul,← sum_degree]
    conv_rhs => rhs;rhs;rw [sum_comm]
    simp only [degree,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    dsimp [c,u]
    rw [wt_symm G p j i]
    split_ifs <;> first | omega | tauto
  have attached : (∑ i, ∑ j, u i j) ≤ 64*Q * ∑ i, wt G p i (f i) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases e : f i = i
    · simp [u,e]
    simp only [u,ite_eq_right e,← mul_sum]
    exact (Nat.le_add_right _ _).trans (h.heavy i e).2
  have pairs : 64*(∑ i, ∑ j, c i j) ≤ 6*(Q*G.cross p + Nat.card V) + 12*(m*k) := by
    simpa only [mul_sum,c,mul_ite,mul_zero,mul_assoc] using h.centers hp hm hs
  have save := Nat.mul_le_mul_left Q h.removed
  rw [mul_add,mul_left_comm] at save
  rw [mul_assoc 64] at attached
  omega

end SumProductProof.Separator

end

