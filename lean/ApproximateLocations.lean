import AnchorStability

/- Metric accuracy of the sampled locations. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth.Net.Placed
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff E} {R : ℝ} {a : ℕ}
variable {S : Type} {w : Tariff S} {i : E → S} {g : Grid → S} {b : Grid → E} {L : Finset E}
variable (hp : Least p) (ha : 0 < a) (hm : 0 < m)
    (he : d.Safe ε) (u : d.Placed w i g b L m a ε R)
include hp ha hm he u

lemma metric (x y : Grid) (hx : size x ≤ R) (hy : size y ≤ R) :
    |(m:ℝ) * (boost a (w.pull g)).gap x y - dist (d.F x) (d.F y)| ≤ m := by
  have t (q : Tariff S) (s t v z : S) (e : (a:ℝ)*q.gap s v ≤ ε) (f : (a:ℝ)*q.gap t z ≤ ε) :
      (a:ℝ)*|q.gap s t - q.gap v z| ≤ 2*ε := by
    linarith only [e,f,mul_le_mul_of_nonneg_left (gap_change q s t v z) (Nat.cast_nonneg a)]
  have g₁ := t w _ _ _ _ (u.moves x hx) (u.moves y hy)
  have g₂ := u.stable.pairs _ (u.anchors x hx) _ (u.anchors y hy)
  rw [w.pull_gap,hp.metric] at g₂
  have g₃ := mul_le_mul_of_nonneg_left
    (gap_change p (b x) (b y) (d.loc (a*m) x) (d.loc (a*m) y)) (Nat.cast_nonneg a)
  simp only [hp.metric _ _] at g₃
  have g₄ : (a:ℝ) * |dist (b x) (b y) - dist (d.loc (a*m) x) (d.loc (a*m) y)| ≤ 2*ε := by
    linarith only [g₃,u.error x hx,u.error y hy]
  have z := abs_sub_le (w.gap (g x) (g y)) (w.gap (i (b x)) (i (b y))) (dist (b x) (b y))
  have c := abs_sub_le (w.gap (g x) (g y)) (dist (b x) (b y))
    (dist (d.loc (a*m) x) (d.loc (a*m) y))
  have r : (a:ℝ)*|w.gap (g x) (g y) - dist (d.loc (a*m) x) (d.loc (a*m) y)| ≤ 1 := by
    linarith only [g₁,g₂,g₄,mul_le_mul_of_nonneg_left z (Nat.cast_nonneg a),
      mul_le_mul_of_nonneg_left c (Nat.cast_nonneg a),he.dist]
  rw [boost,Tariff.scale_gap,Tariff.pull_gap,← d.loc_dist (Nat.mul_pos ha hm),Nat.cast_mul,
    mul_comm (a:ℝ) m,mul_assoc,← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < m),
    abs_of_pos (by positivity : (0:ℝ) < a)]
  exact mul_le_of_le_one_right (by positivity) r


end
end Ledger.Smooth.Net.Placed
