import SliceExpansion

/- Chapter 7. The small secondary error pays twice for the loss from the grade count and the local factors. The unrounded kernel can instead be charged to the exceptional length. -/
set_option autoImplicit false
set_option maxHeartbeats 1860000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] [Fintype Y] {f : X → ℤ} {u : X × Y → ℝ}

def saving (w n : ℕ) : ℝ := -30*w*n

lemma saving_add (w n m : ℕ) : saving w (n+m) = saving w n + saving w m := by
  simp [saving,mul_add]

variable {L : Slice g C w n P f}

lemma Slice.Est.raise (h : L.Est u a) (e : a ≤ b) : L.Est u b :=
  fun j y => (h j y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (Nat.cast_nonneg _))

lemma Slice.crude (L : Slice g C w n P f) (hw : 0 < w) (hn : 0 < n)
    (hx : (Fintype.card X:ℝ) ≤ exp r) (hu : ∀ z, |u z| ≤ exp b) (hk : r+b ≤ a) :
    L.Est u (saving w n + a - 1) := by
  intro j y
  have hc : 1 ≤ (Fintype.card Y:ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos_iff.mpr ⟨y⟩)
  refine (act_bound (L.norm j) hx hu y).trans
    ((Real.exp_le_exp.mpr ?_).trans (le_mul_of_one_le_left (Real.exp_pos _).le hc))
  have h : (1:ℝ) ≤ (w:ℝ)*n := by exact_mod_cast (show 1 ≤ w*n from mul_pos hw hn)
  unfold saving
  linarith

lemma Slice.Est.sub {v : X × Y → ℝ} (h : L.Est u (a-1)) (k : L.Est v (a-1)) :
    L.Est (u-v) a := by
  intro j y
  rw [act_sub]
  refine (abs_sub ..).trans ((add_le_add (h j y) (k j y)).trans ?_)
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [show log L.den+a+g.γ*L.grade j = (log L.den+(a-1)+g.γ*L.grade j)+1 by ring,Real.exp_add _ 1]
  have v := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1)
    (Real.exp_pos (log L.den+(a-1)+g.γ*L.grade j)).le
  linarith only [v]

end Ledger.Lift

end

