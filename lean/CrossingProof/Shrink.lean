import CrossingProof.Decay

/- Chapter 8. §8.3. A choice of 100b rounds suffices once 2^b covers 8 times the requested shrinkage, with arbitrary additional rounds allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

lemma shrink (z : ℕ → ℕ) {Q a b n N C : ℕ} (ha : 2*a ≤ Q)
    (hb : 8*a ≤ 2^b) (hn : 100*b ≤ n) (start : z 0 ≤ 4*N)
    (h : ∀ t < n, 100*(Q*z (t+1)) ≤ 99*(Q*z t)+(N+C)) :
    a*z n ≤ N+C := by
  by_cases q : Q = 0
  · have e : a = 0 := by omega
    simp [e]
  have step (i) (hi : i < n) : Q*z (i+1)-(N+C) ≤ Q*z i-(N+C) := by
    have := h i hi
    omega
  have atEnd : Q*z n-(N+C) ≤ Q*z (100*b)-(N+C) := by
    suffices ∀ i, 100*b ≤ i → i ≤ n → Q*z i-(N+C) ≤ Q*z (100*b)-(N+C) from
      this n hn le_rfl
    intro i ge le
    induction i,ge using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact (step i le).trans (ih (by omega))
  have d := decay (fun i => Q*z i) (b:=b) (F:=N+C) (fun t ht => h t (ht.trans_le hn))
  have r := (Nat.mul_le_mul hb atEnd).trans (d.trans (Nat.mul_le_mul_left _ start))
  rw [mul_assoc,mul_left_comm Q] at r
  have loss := Nat.mul_le_mul_right (N+C) ha
  have w := Nat.mul_le_mul_left a (show Q*z n ≤ Q*z n-(N+C)+(N+C) by omega)
  rw [mul_add] at w
  rw [mul_assoc] at loss
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero q)
  rw [mul_left_comm Q]
  have grow := Nat.mul_le_mul_left Q (Nat.le_add_right N C)
  omega

end SumProductProof.Separator

end

