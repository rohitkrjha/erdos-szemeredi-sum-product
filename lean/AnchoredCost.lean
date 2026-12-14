import GridPlacement

/- The aggregated cost at the original positions dominates the smoothed lower estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth.Net
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff Grid} {R : ℝ}
variable {w : Tariff (Toss m (r*m) → Grid)}
    (h : Bary q (Toss m (r*m)) w)
    (hr : d.Wide r) (hm : 0 < m) (e : d.Chart q m R)

def loss (d : Net p T) (r : ℕ) := 2*d.cloud r + 1

lemma loss_nn (d : Net p T) (r : ℕ) : 0 ≤ d.loss r := by
  have := d.cloud_pos r
  unfold loss
  positivity

include e hm h hr in
lemma Chart.tightened (hx : 2*n + d.rim m r ≤ R) :
    tight (boost m (placing w)) d.F (2*n+d.M) (m*d.loss r) := by
  have b : d.M ≤ d.M * m := le_mul_of_one_le_right d.positive.le (by exact_mod_cast hm)
  have c (x : Grid) (ux : size x ≤ 2*n + d.M) :
      size x + 4*(r*m:ℝ) ≤ R := by unfold rim at hx; linarith only [ux,hx,b]
  have a (x : Grid) (ux : size x ≤ 2*n + d.M) :
      size x ≤ R := (le_add_of_nonneg_right (by positivity)).trans (c x ux)
  intro x ux y uy
  let u := blurred m r id
  let v := fixed (S:=Grid) (Toss m (r*m))
  have l : w.gap (v x) (v y) = q.gap x y := by rw [← w.pull_gap v,h.keep]
  have j := (abs_le.mp (e.metric x y (a _ ux) (a _ uy))).1
  have t : q.gap x y ≤ w.gap (u x) (u y) + 2*d.cloud r := by
    have z : w.gap (u x) (v x) ≤ d.cloud r := e.point h hm hr.1 _ (c x ux)
    rw [w.gap_swap] at z
    have s : w.gap (u y) (v y) ≤ d.cloud r := e.point h hm hr.1 _ (c y uy)
    linarith only [l,w.gap_triangle (v x) (u x) (v y),w.gap_triangle (u x) (u y) (v y),z,s]
  rw [boost,placing,Tariff.scale_gap,Tariff.pull_gap,loss]
  change _ ≤ (m:ℝ) * w.gap (u x) (u y) + _
  linarith only [j,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg m)]

omit [NormedAddCommGroup E] in
lemma work_boost (m : ℕ) (q : Tariff Grid) (T : Pack E) (v : E → Grid) (n : ℕ) :
    Work (boost m q) v n T = m * Work q v n T := by
  unfold Work
  rw [Finset.mul_sum]
  rfl

include e hm hr in
theorem Chart.lower (hx : 2*n + d.rim m r ≤ R) :
    (n:ℝ)^2 * (p.cost T - 1) ≤
    m * Work q d.v (n+r*m+r*m) T + d.C * (n * (2*(m*d.loss r))) := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero r := ⟨hr.1.ne'⟩
  obtain ⟨w,k⟩ := q.means (Toss m (r*m))
  have a := d.force (boost m (placing w)) n (m*d.loss r) (mul_nonneg (by positivity) (d.loss_nn _))
    (e.tightened k hr hm hx)
    (fun x ux => e.fine_cost k hr hm x ((add_le_add ux le_rfl).trans hx))
  rw [work_boost] at a
  apply a.trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold Work localize placing
  simp only [Tariff.pull_twice]
  exact average k hr.1 hm n d.v T id


end
end Ledger.Smooth.Net
