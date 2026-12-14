import TestDisplacements

/- A smoothed placement passes all the tests and retains all the large distances. -/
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

def placing (w : Tariff (Toss m (r*m) → Grid)) := w.pull (blurred m r id)
def boost (m : ℕ) (q : Tariff Grid) := q.scale m (by positivity)

include h hr hm e in
lemma Chart.fine_cost (x : Grid) (hx : size x + d.rim m r ≤ R)
    (W : Pack E) (hW : W ∈ d.tests) :
    (localize (boost m (placing w)) d.v x).cost W ≤ (p.pull (d.F ∘ d.v)).cost W + d.δ := by
  have a := transfer (g:=id) h hr.1 hm x x d.v W (d.rad W hW) (e.shift x hx W hW)
    (d.cloud_pos r).le
    (fun i k j => (e.moves hm x _ hx (d.rad _ hW i k) j).1)
    (fun i k j => (e.moves hm x _ hx (d.rad _ hW i k) j).2)
  have v := (mul_le_mul_of_nonneg_right (d.mod _ hW)
    (show 0 ≤ 4*d.M^2*d.cloud r/r^2 by have := d.cloud_pos r; positivity)).trans hr.2
  change (m:ℝ) * ((w.pull (blurred m r id)).pull (fun i => x + d.v i)).cost W ≤ _
  rw [Tariff.pull_twice]
  refine a.trans ?_
  linarith only [v]

include h hm e in
lemma Chart.point (ht : 0 < r) (x : Grid) (hx : size x + 4*(r*m:ℝ) ≤ R) :
    w.gap (blurred m r id x) (fixed _ x) ≤ d.cloud r := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero r := ⟨ht.ne'⟩
  apply h.stationary
  intro j
  have u := size_noise j
  push_cast at u
  have a := d.positive
  change q.gap (x+noise j) x ≤ _
  apply e.near hm ((size_add ..).trans ((add_le_add le_rfl u).trans hx))
    ((le_add_of_nonneg_right (by positivity)).trans hx)
  rw [add_sub_cancel_left,rim]
  linarith only [u,mul_nonneg a.le (Nat.cast_nonneg (α:=ℝ) m)]


end
end Ledger.Smooth.Net
