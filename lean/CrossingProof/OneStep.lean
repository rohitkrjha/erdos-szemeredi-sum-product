import CrossingProof.Uncross
import CrossingProof.Branches

/- Chapter 8. §8.2. Charge one factor for the size of an integer coefficient and one for the number of states. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Crossing
variable {N w s C : ℕ} {P : Polygon N w s}
variable {k r B m n b c d p : ℕ}

lemma Spot.replace (a : P.Spot k) (h : P.Small C) (hk : k ≤ w)
    (t : Fin r → Term k) (ht : ∀ i, (t i).Small B)
    (he : ∀ z, Almost p (a.test z) (∑ i, (2:ℝ)^(t i).e * (a.resolved (t i) z : ℝ)))
    (ih : ∀ Q : Polygon N w s, Q.Small (C+4*B+4) → Q.energy + 2*k ≤ P.energy →
      Q.Approx m c)
    (hr : r ≤ 2^b) (hd : b+c ≤ d)
    (hp : C*w + (C*w + (n+1)) ≤ p) (hm : B*k + (b + (n+1)) ≤ m) :
    P.Approx n d := by
  choose Q hQ drop table using fun i => a.child (t i) hk h (ht i)
  refine Approx.join (fun i => (t i).e) Q (fun i => (ht i).1)
    (by simpa only [Fintype.card_fin] using hr) (fun i => ih _ (hQ i) (drop i)) ?_ hd hm
  intro x
  rw [a.eval_test]
  simp only [table, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Almost.sum h.card
  intro y
  have bnd : |a.kernel (x,y)| ≤ 2^(C*w) := by
    unfold kernel
    split
    · exact h.weight _
    simp
  have g := (he (x,y)).scale (n := C*w+(n+1))
    ((Above.int _).mono (by omega)) (Below.int bnd) hp
  simpa only [Finset.mul_sum,mul_left_comm (a.kernel (x,y) : ℝ)] using g

end SumProductProof.Patch.Polygon

end

