import UniformLists

/- Chapter 7. Extend the estimates multiplicatively to all words. A fixed number of short letters only requires a fixed additive allowance in the exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable {e : ℕ × Tile S} {D : Finset (ℕ × Tile S)} {H G : Graded S}
  {A B K E δ γ ε t τ : ℝ} {s m : ℕ}

lemma ListModel.word {x : Tile S} (h : ListModel D l H d w γ K B b r t)
    (u : Word D n x) :
    Model H d w γ K B (l*n) (x^l) (b*↑(l*n)) (r*↑(l*n)) (t*↑(l*n)) := by
  induction u with
  | nil => simpa only [Nat.mul_zero,one_pow,Nat.cast_zero,mul_zero] using
      (Model.idle H d w γ K B)
  | @step j k x y _ e ih =>
    have a := h (k,y) e
    dsimp only at a
    rw [Nat.mul_add,mul_pow,Nat.cast_add,mul_add,mul_add,mul_add]
    exact ih.join a

def Full (D : Finset (ℕ × Tile S)) (H : Graded S) (d w : ℕ)
    (γ K B b τ : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∀ x, Word D n x →
    Model H d w γ K B n x (b*n) (2*τ*n) n

lemma finish_rates (hK : 1 ≤ K) (ht : 0 < τ) (b c : ℝ) (L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u j : ℕ, n = u+j → j ≤ L →
      b*u + c*j ≤ max b c * n ∧ τ*u + c*j ≤ 2*τ*n ∧ K*j ≤ n := by
  filter_upwards [fixed_loss ht (max 0 c * L),fixed_loss (by norm_num : (0:ℝ)<1) (K*L)]
    with n hv hw u j e hj
  have k := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) (show 0 ≤ K by linarith)
  have p := mul_le_mul (le_max_right 0 c) (Nat.cast_le.mpr hj) (Nat.cast_nonneg j) (le_max_left ..)
  have q := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show u ≤ n by omega)) ht.le
  refine ⟨?_,by linarith,by linarith⟩
  rw [e,Nat.cast_add,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))

end Ledger.Lift

end

