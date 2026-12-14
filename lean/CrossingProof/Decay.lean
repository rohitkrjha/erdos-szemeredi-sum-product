import CrossingProof.CutGoal

/- Chapter 8. §8.3. Telescoping a decreasing sequence above a floor. Each block of 100 rounds at least halves the excess. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

lemma decay (x : ℕ → ℕ) {b F : ℕ}
    (h : ∀ i < 100*b, 100*x (i+1) ≤ 99*x i + F) :
    2^b * (x (100*b) - F) ≤ x 0 := by
  let y i := x i - F
  have one (i) (hi : i < 100*b) : 100*y (i+1) ≤ 99*y i := by
    have := h i hi
    dsimp [y]
    omega
  have many (i j) (hj : i+j ≤ 100*b) : j*y (i+j) + 100*y (i+j) ≤ 100*y i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have g := one (i+j) (by omega)
      have k := Nat.mul_le_mul_left j (show y (i+j+1) ≤ y (i+j) by omega)
      specialize ih (by omega)
      rw [Nat.succ_mul,← Nat.add_assoc]
      omega
  suffices ∀ n ≤ b, 2^n*y (100*n) ≤ x 0 from this _ le_rfl
  intro n hn
  induction n with
  | zero => simp [y]
  | succ n ih =>
    have a := many (100*n) 100 (by omega)
    rw [pow_succ,mul_assoc,Nat.mul_succ]
    exact le_trans (Nat.mul_le_mul_left (2^n) (show 2*y (100*n+100) ≤ y (100*n) by omega))
      (ih (by omega))

end SumProductProof.Separator

end

