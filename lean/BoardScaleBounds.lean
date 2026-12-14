import BoardBaseScale

/- The two alphabet costs, the number of available layers and
the concatenation over layers all meet their required scales. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
namespace ScaleBounds
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open BaseScale WordComparison Placement WordLength ArrayBudget
open Real (sqrt)
variable {M₀ a k l r h n m N : ℕ} {ζ β K g t : ℝ}
    (S : Base M₀ a k l r h ζ β K g t)
    (L : Length (K*n*r) m N)

include S

lemma kp : 2 ≤ K :=
  le_trans (le_add_of_nonneg_right (by positivity)) S.magnitude

lemma small : flare ≤ 10 := S.good.small.trans
  (by linarith only [S.above])

lemma big (hn : 0 < n) : 2 ≤ K*n*r := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact (kp S).trans ((le_mul_of_one_le_right (by linarith [kp S]) hn').trans
    (le_mul_of_one_le_right (mul_nonneg (by linarith [kp S]) (Nat.cast_nonneg _)) S.rpos))

lemma first_size : (k:ℝ) ≤ exp (r*log 2-ArrayBudget.rate r) := by
  have h : ArrayBudget.rate r ≤ r*log 2-ArrayBudget.rate r := by unfold ArrayBudget.rate; linarith
  exact (S.first.trans h).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))

lemma last_size : (l:ℝ) ≤ exp (DyadicPlan.unitSize r h*log 2 - g*ArrayBudget.rate r) := by
  have hh : g*ArrayBudget.rate r = DyadicPlan.unitSize r h*log 2 - g*ArrayBudget.rate r := by
    rw [S.size,DyadicPlan.unitSize,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ArrayBudget.rate]
    ring
  exact ((S.last.trans (le_mul_of_one_le_left (rate_pos _) S.far)).trans hh.le).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

include L in
lemma room : log N ≤ β*n*(g*ArrayBudget.rate r-ArrayBudget.rate r)/2 := by
  unfold ArrayBudget.rate
  linarith only [L.room,mul_le_mul_of_nonneg_right S.cross
    (show 0 ≤ (n:ℝ)*r by positivity)]

include L in
lemma slots :
    (dist (M t) (T g)*n + debit M₀ n r t)*((m:ℝ)+1)+1 < N := by
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
    le_rfl) L.slots
  unfold debit
  linarith only [mul_le_mul_of_nonneg_right S.seats (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right (small S) (show 0 ≤ (M₀:ℝ)*n*r by positivity)]

end
end ScaleBounds
