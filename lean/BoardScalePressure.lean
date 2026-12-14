import BoardScaleBounds

/- A linear estimate in nr covers the two geometric losses.
The fixed price terms and the square-root term each use a
fifth of the gain from recording the tested position. -/
set_option autoImplicit false
set_option maxHeartbeats 975000
namespace ScalePressure
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open BaseScale WordComparison Placement WordLength ArrayBudget
open Real (sqrt)
variable {M₀ a k l r h n m N : ℕ} {ζ β K g t : ℝ}
    (S : Base M₀ a k l r h ζ β K g t)
    (L : Length (K*n*r) m N)
open ScaleBounds
include S L

lemma light (hn : 0 < n) :
    debit M₀ n r t + 6*t*log (↑m+1) + t*(vertical M₀ n r N g + log 2) ≤
      (β*log 2/8)*n*r := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : (n:ℝ) ≤ n*(r:ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg n) S.rpos
  have hz : 2*(n:ℝ)*log 2+log 2 ≤ 3*n*r := by
    linarith only [Real.log_two_lt_d9,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (Nat.cast_nonneg n),hr,hn']
  have hm := mul_le_mul_of_nonneg_right S.good.small
    (show 0 ≤ (M₀:ℝ)*n*r by positivity)
  have hx := mul_le_mul_of_nonneg_left L.above S.pos.le
  unfold debit vertical
  linarith only [hm,hx,mul_le_mul_of_nonneg_left L.room S.pos.le,
    mul_le_mul_of_nonneg_left hz S.pos.le,mul_le_mul_of_nonneg_right S.tilt
      (show 0 ≤ (n:ℝ)*r by positivity)]

lemma cancel (hn : 0 < n) :
    debit M₀ n r t + dist (M t) (T g)*n + tax g t + 6*t*log (↑m+1) +
      t*(vertical M₀ n r N g+log 2) ≤ n*gain β r := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht := le_mul_of_one_le_right (tax_pos g t) hn'
  unfold gain PacketCosts.gain ArrayBudget.rate
  linarith only [light S L hn,ht,mul_le_mul_of_nonneg_right S.axis (Nat.cast_nonneg n)]
lemma square (hn : 0 < n) :
    12*√(log (↑m+1)) ≤ unit K t * n*r := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr := S.rpos
  have hk : 0 < K := by linarith [kp S]
  have hu : 0 < unit K t := by have := S.good.pos; unfold unit; positivity
  have he := S.root.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg r) hn') (sq_nonneg _))
  rw [← le_div_iff₀' (by norm_num : (0:ℝ)<12),Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  linarith only [L.above,mul_le_mul_of_nonneg_right he (show 0 ≤ (n:ℝ)*r by positivity)]

lemma win (hz : 0 < ζ) (hn : 0 < n) :
    dist (M t) (T g)*n + debit M₀ n r t + buffer g t ζ + 2*tax g t + 1 +
      dist A (T g)*n*a + 12*√(log (↑m+1)) + 3*log 2 < flare/20 * log (↑m+1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hf : 0 ≤ fixed g t ζ := by
    unfold fixed
    have hb := buffer_pos hz g t
    have hw := tax_pos g t
    have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
    positivity
  have hc := le_mul_of_one_le_right hf hn'
  have hv := mul_le_mul_of_nonneg_right S.win (Nat.cast_nonneg n)
  have hu := square S L hn
  have hs : 100*(M₀:ℝ) < K := by linarith [S.magnitude,Nat.cast_nonneg (α:=ℝ) M₀]
  have hx : 0 < flare*n*r := by
    have := S.good.pos
    have hr := zero_lt_one.trans_le S.rpos
    positivity
  unfold fixed at hc hv
  unfold unit at hv hu
  unfold debit
  linarith only [hc,hv,hu,mul_pos (show 0 < K by linarith [kp S]) hx,mul_lt_mul_of_pos_right hs hx,
    mul_le_mul_of_nonneg_left L.below S.good.pos.le]
theorem valid (hz : 0 < ζ) (hn : 0 < n) :
    Valid M₀ a k l r h n N m ζ β g t :=
  ⟨S.size,S.far,S.pos.le,S.above,S.good,L.pos,L.height,first_size S,last_size S,
    room S L,slots S L,cancel S L hn,win S L hz hn⟩

end
end ScalePressure
