import SpareCombinations
import AttachingRemainders

/- It suffices to simulate large batches of any one fixed size. The size may depend on the requested precision. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

open Filter
variable {ε δ : ℝ}

def Batches (D : Finset (ℕ × Tile S)) (B : Menu S) (ε : ℝ) (a : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ E, Valid E B ∧ ∃ b : ℕ, ∀ᶠ i : ℕ in atTop,
    ∀ {x : Tile S}, Word D i x → ∀ U : Pack S, Tile.make U = x^m →
      Approx E (m*i) U.B U.x (a*(m*i)) (b*i) (exp (ε*↑(m*i)))

lemma rate_bound (ε : ℝ) : ∃ k : ℕ, ∀ n : ℕ, exp (ε*n) ≤ box (k*n) := by
  obtain ⟨k,hk⟩ := unbounded (exp ε)
  refine ⟨k,fun n => ?_⟩
  rw [mul_comm,Real.exp_nat_mul,Dyad.mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hk _

lemma rate_tail (he : 0 < ε) (k L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l j : ℕ, l ≤ n → j ≤ L →
      exp (ε/2*l) * box (k*j) ≤ exp (ε*n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (log 2*↑(k*L)/(ε/2))
  have h := (div_lt_iff₀ (half_pos he)).mp hN
  filter_upwards [eventually_ge_atTop N] with n hn l j hl hj
  apply le_trans (mul_le_mul_of_nonneg_left (mono (Nat.mul_le_mul_left k hj)) (Real.exp_pos _).le)
  rw [← expo,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (half_pos he).le
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (half_pos he).le
  linarith only [h,h₁,h₂]

lemma approx_tail {l : ℕ} (q : Approx D n P f (a+1+c) b r)
    (hd : D ⊆ E) (k : Combo E j Q g s) (hg : ∀ t, |(g t:ℝ)| ≤ box c)
    (hs : 0 ≤ s) (hr : r*s ≤ box i)
    (hl : ∀ y, Outputs E (n+j) (P.prod Q) y → ∀ t, |(y t:ℝ)| ≤ box l) :
    Approx E (n+j) (P.prod Q) (tmul f g) a (a+1+i+l+b+1) (r*s) := by
  refine q.attach hg hs hr (fun y h => ?_) hl
  simpa only [one_mul] using (Combo.unit (h.mono hd) le_rfl).join k

end
end Ledger
