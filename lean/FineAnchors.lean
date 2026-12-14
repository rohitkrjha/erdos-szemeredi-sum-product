import CoarseAnchors
import PanelSamples

/- One simultaneous choice of the hidden labels giving all upper estimates. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth.Layout
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}

def assignment (i : E → S) (m : ℕ) (x : Grid) : l.Slots m → S := i ∘ l.pick m x

theorem upper (hp : Least p) (hm : 0 < m) (h : l.Ready (w.pull i))
    {u : Tariff (l.Slots m → S)} (b : Bary w (l.Slots m) u)
    (hx : size x ≤ 2 * ((l.H*(l.a*m):ℕ):ℝ))
    (W : Pack E) (hW : W ∈ l.d.tests) :
    ((l.a*m:ℕ):ℝ) * (u.pull (fun s => l.assignment i m (x + l.d.v s))).cost W ≤ p.cost W + 1 := by
  let f := i ∘ l.sample (l.a*m)
  let v := fun y : l.Slots m → Grid => f ∘ y
  have j : Bary (Net.boost l.a (w.pull f)) (l.Slots m)
      ((u.pull v).scale l.a (by positivity)) := (b.change_sites f).scale _ _
  have t := ((l.sample_chart hp hm h).fine_cost j l.wide hm _ (l.slack m hx) W hW).trans
    (l.d.close W hW)
  change (m:ℝ) * ((l.a:ℝ)*(((u.pull v).pull (blurred m l.r id)).pull
    (fun s => x + l.d.v s)).cost W) ≤ _ at t
  rw [Tariff.pull_twice,Tariff.pull_twice,← mul_assoc,mul_comm (m:ℝ)] at t
  rw [Nat.cast_mul]
  refine le_trans (le_of_eq (congrArg (fun z : ℝ => (l.a:ℝ)*m*z) ?_)) t
  apply Tariff.pull_same
  intro s hs
  unfold assignment
  rw [l.pick_used hm hx _ (l.d.rad W hW s ((W.mem_rangeSet _).mpr hs))]
  rfl


end
end Ledger.Smooth.Layout
