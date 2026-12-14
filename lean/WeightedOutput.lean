import GradeGrouping

/- Chapter 7. Integer outputs of a prescribed length and grade. Zero is always allowed and renaming does not affect eligibility. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S X Y I J : Type} {P : Board S X} {Q : Board S Y} {H K : Graded S}
    {n m d w : ℕ} {i j : ℤ} {a b c r s t γ : ℝ}
    {x : X → ℝ} {y : Y → ℝ}

variable [Finite X] [Finite Y] {f : X → ℤ} {g : Y → ℤ}

def Eligible (H : Graded S) (n : ℕ) (i : ℤ) (P : Board S X) (f : X → ℤ) : Prop :=
  ∀ h : f ≠ 0, GWord H n i (Tile.make ⟨X,P,f,h⟩)

lemma Eligible.mono (e : Eligible H n i P f) (h : H ⊆ K) :
    Eligible K n i P f := fun l => (e l).mono h

lemma Eligible.join (e : Eligible H n i P f) (u : Eligible H m j Q g) :
    Eligible H (n+m) (i+j) (P.prod Q) (tmul f g) := by
  intro l
  have a : f ≠ 0 := by rintro rfl; exact l (by ext; simp)
  have b : g ≠ 0 := by rintro rfl; exact l (by ext; simp)
  exact .join (e a) (u b)

def Terms (I : Type) [Fintype I] (r : ℝ) := (Fintype.card I:ℝ) ≤ exp r

lemma Terms.mono [Fintype I] (h : Terms I r) (e : r ≤ s) : Terms I s :=
  h.trans (Real.exp_le_exp.mpr e)

lemma Terms.join [Fintype I] [Fintype J] (h : Terms I r) (k : Terms J s) :
    Terms (I × J) (r+s) := by
  rw [Terms,Fintype.card_prod,Nat.cast_mul,Real.exp_add]
  exact mul_le_mul h k (Nat.cast_nonneg _) (Real.exp_pos _).le

lemma Terms.unit (h : 0 ≤ r) : Terms Unit r := by
  simpa [Terms] using Real.one_le_exp h

lemma abs_times {x y : ℝ} (h : |x| ≤ exp a) (g : |y| ≤ exp b) : |x*y| ≤ exp (a+b) := by
  rw [abs_mul,Real.exp_add]
  exact mul_le_mul h g (abs_nonneg _) (Real.exp_pos _).le

end Ledger.Lift

end

