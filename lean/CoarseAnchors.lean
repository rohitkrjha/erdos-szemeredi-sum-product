import FixedLayout

/- Any placement tethered to its coarse anchors pays the target total cost. -/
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

lemma anchor_in (j : ℕ) (x : Grid) : l.anchor j x ∈ l.centers :=
  l.groups.coarse.mem _

theorem forced (hp : Least p) (hj : 0 < j) (h : l.Ready (w.pull i))
    (u : ∀ x, size x ≤ l.radius j → w.gap (g x) (i (l.anchor j x)) ≤ l.ε) :
    (l.H:ℝ)^2 * (p.cost T - 2) * j ≤ Work (w.pull g) l.d.v (l.H*j) T := by
  have t : l.d.Placed w i g (l.anchor j) l.centers j 1 l.ε (l.radius j) := by
    refine ⟨h.1,fun x _ => l.anchor_in j x,?_,?_⟩
    · intro x hx
      rw [Nat.cast_one,one_mul,one_mul]
      exact l.groups.coarse.close _ (l.in_range hj hx)
    intro x hx
    rw [Nat.cast_one,one_mul]
    exact u x hx
  have z := t.chart hp one_pos hj l.safe
  have b : Net.boost 1 (w.pull g) = w.pull g := Tariff.ext fun A => by
    simp [Net.boost]
  rw [b] at z
  exact l.side.2 _ hj _ z

theorem sample_chart (hp : Least p) (hm : 0 < m) (h : l.Ready (w.pull i)) :
    l.d.Chart (Net.boost l.a (w.pull (i ∘ l.sample (l.a*m)))) m (l.radius (l.a*m)) := by
  have t : l.d.Placed w i (i ∘ l.sample (l.a*m)) (l.sample (l.a*m))
      l.groups.fine.points m l.a l.ε (l.radius (l.a*m)) := by
    refine ⟨h.2.1,fun _ _ => l.groups.fine.mem _,?_,?_⟩
    · intro x hx
      have v := Nat.mul_pos l.groups.pos hm
      exact (le_div_iff₀' (by exact_mod_cast l.groups.pos : 0 < (l.a:ℝ))).mp
        (l.groups.fine.close _ (l.in_range v hx))
    intro x _
    rw [Function.comp_apply,w.gap_self,mul_zero]
    exact l.safe.pos.le
  exact t.chart hp l.groups.pos hm l.safe


end
end Ledger.Smooth.Layout
