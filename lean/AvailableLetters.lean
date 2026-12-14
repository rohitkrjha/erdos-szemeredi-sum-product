import FixedCosts

/- Chapter 7. Every rational restriction of a supported option supplies blocks at all repetition counts. The number of sites and polynomial degree are fixed before the repetition count is chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 1780000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

def Available (i : S → R) (W : Menu R) (e : ℕ × Tile S) :=
  0 < e.1 ∧ Menu.Gives (W^e.1) (Tile.send i e.2)

def Plenty (g : Stretch i) (C : Menu S) (w : ℕ) (e : ℕ × Tile S)
    (A : ℝ) (s k : ℕ) :=
  0 < e.1 ∧ ∀ (l : ℕ), 0 < l → ∀ K ≥ A,
    ∃ (X : Type) (_ : Fintype X) (P : Board R X) (f : X → ℤ) (V : Pack S),
      Tile.make V = e.2^l ∧ ∃ M : Block g C w (l*e.1) l K P f V,
        M.D.card = s ∧ Fintype.card M.L.J ≤ (l+1)^k

lemma extend_cost {D : Finset R} {A K : ℝ} (h : 0 ≤ A) (hn : 0 < n)
    (hc : 2*A + rate D A ≤ K) :
    A*l + A*l + rate D A*l ≤ K*↑(l*n) ∧ A*l ≤ K*↑(l*n) := by
  have v : 0 ≤ rate D A := by unfold rate; positivity
  have u : 0 ≤ K := by linarith
  have a := mul_le_mul_of_nonneg_left
    (show (l:ℝ) ≤ ↑(l*n) by exact_mod_cast Nat.le_mul_of_pos_right l hn) u
  have b := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) l)
  constructor
  · linarith
  linarith [mul_nonneg h (Nat.cast_nonneg (α:=ℝ) l),mul_nonneg v (Nat.cast_nonneg (α:=ℝ) l)]

end Ledger.Lift

end

