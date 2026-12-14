import BoardWordComparison
import PacketCosts

/- The scale inequalities are independent of the probe dimensions,
matrix entries, heights, packet dimensions and residue primes. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace ArrayBudget
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement WordComparison
open Real (sqrt)

def debit (M₀ n r : ℕ) (_t : ℝ) := 2*flare*M₀*n*r
def vertical (M₀ n r N : ℕ) (g : ℝ) :=
  log N + n*(M₀*(r:ℝ)*(1+g)+2*log 2)
def buffer (g t ζ : ℝ) := 1+charges.extra (sites g t) ζ
def rate (r : ℕ) := r*log 2/2
def gain (β : ℝ) (r : ℕ) := PacketCosts.gain β (rate r)

structure Valid (M₀ a k l r h n N m : ℕ) (ζ β g t : ℝ) : Prop where
  size : g = 4^h
  far : 1 ≤ g
  nonneg : 0 ≤ t
  small : t ≤ 1
  tilt : Advantage g t
  step : 0 < m
  height : 0 < N
  first : (k:ℝ) ≤ exp (r*log 2-rate r)
  last : (l:ℝ) ≤ exp (DyadicPlan.unitSize r h * log 2 - g*rate r)
  room : log N ≤ β*n*(g*rate r-rate r)/2
  slots : (dist (M t) (T g)*n + debit M₀ n r t)*(↑m+1) + 1 < N
  cancel : debit M₀ n r t + dist (M t) (T g)*n + tax g t + 6*t*log (↑m+1) +
      t*(vertical M₀ n r N g+log 2) ≤ n*gain β r
  win : dist (M t) (T g)*n + debit M₀ n r t + buffer g t ζ + 2*tax g t + 1 +
      dist A (T g)*n*a + 12*√(log (↑m+1)) + 3*log 2 < flare/20 * log (↑m+1)
variable {g t ζ : ℝ}
lemma tax_pos (g t : ℝ) : 0 ≤ tax g t :=
  mul_nonneg (charges.positive _) (Real.log_nonneg (by norm_num))

lemma buffer_pos (hz : 0 < ζ) (g t : ℝ) : 0 ≤ buffer g t ζ :=
  add_nonneg zero_le_one ((charges.toll_nn _).trans
    (charges.extra_ge _ hz))

omit F in
lemma rate_pos (r : ℕ) : 0 ≤ rate r := by
  have := Real.log_pos (by norm_num : (1:ℝ) < 2)
  unfold rate
  positivity

end
end ArrayBudget
