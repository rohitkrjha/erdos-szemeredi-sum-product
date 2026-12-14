import PlaneSamples
import SampledChart

/- A narrow panel surrounds each coarse anchor, independent of the final number of sites. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] {p : Tariff E}
    {D : Finset E} {x y : E} {a b ε δ R : ℝ}
variable {B : ℝ}

structure Panels (p : Tariff E) (R B ε : ℝ) where
  a : ℕ
  pos : 0 < a
  coarse : Samples E R ε
  fine : Samples E R (ε/a)
  labels : E → Finset E
  center : ∀ x, x ∈ labels x
  charge : ∀ x, p.width (labels x) ≤ ε/4
  join : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → (a:ℝ)*dist y x ≤ B →
    fine.take y ∈ labels (coarse.take x)

lemma Stage.panels (d : Stage) {p : Tariff d.E} (hp : Least p) (R B : ℝ) (he : 0 < ε) :
    Nonempty (Panels p R B ε) := by
  obtain ⟨δ,u,_,l⟩ := Smooth.small (3*d.panelFactor) _ (by positivity : 0 < ε/4)
  let γ := min δ ε
  have v : 0 < γ := lt_min u he
  obtain ⟨a,h⟩ := exists_nat_gt (max 0 (B/γ))
  have c : (0:ℝ) < a := (le_max_left _ _).trans_lt h
  obtain ⟨z⟩ := d.samples R v
  obtain ⟨w⟩ := d.samples R (lt_min v (div_pos he c))
  let D := fun x => insert x (w.points.filter fun y => dist y x ≤ 3*γ)
  have small : ∀ x, p.width (D x) ≤ ε/4 := by
    intro x
    have k : x ∈ D x := Finset.mem_insert_self ..
    have g (y : d.E) (hy : y ∈ D x) : dist y x ≤ 3*γ := by
      rcases Finset.mem_insert.mp hy with rfl|t
      · rw [dist_self];positivity
      exact (Finset.mem_filter.mp t).2
    apply (d.small_panel hp ⟨_,k⟩ g).trans
    have := d.factor_pos
    linarith only [l,mul_le_mul_of_nonneg_left (show γ ≤ δ from min_le_left _ _) this.le]
  refine ⟨⟨a,by exact_mod_cast c,
    ⟨z.points,z.take,z.mem,fun x hx => (z.close _ hx).trans (min_le_right ..)⟩,
    ⟨w.points,w.take,w.mem,fun x hx => (w.close _ hx).trans (min_le_right ..)⟩,
    D,fun x => Finset.mem_insert_self ..,small,?_⟩⟩
  intro x y hx hy e
  have r := (div_lt_iff₀ v).mp ((le_max_right ..).trans_lt h)
  have g := (mul_le_mul_iff_right₀ c).mp (e.trans r.le)
  have b := z.close _ hx
  rw [dist_comm] at b
  apply Finset.mem_insert_of_mem
  apply Finset.mem_filter.mpr
  refine ⟨w.mem y,?_⟩
  change dist (w.take y) (z.take x) ≤ 3*γ
  linarith only [b,g,(w.close _ hy).trans (min_le_left _ _),
    dist_triangle (w.take y) y (z.take x),dist_triangle y x (z.take x)]


end
end Ledger
