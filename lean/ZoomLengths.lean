import RescaledFan

/- Distances along the two families of curves. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Fan
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable (d : Fan)


lemma rise (x t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∀ᶠ n in atTop, (d.zoom n).gap (x,t) (x,s) = |t-s| * d.height (d.foot n x) := by
  filter_upwards [small t,small s] with n h g
  have u := unit_pos n
  rw [d.zoom_eq _ ht hs, (d.vertical _).distance (mul_nonneg u.le ht) h
    (mul_nonneg u.le hs) g, ← mul_sub, abs_mul,abs_of_pos u,height,← mul_assoc,inv_mul_cancel_left₀ u.ne']

lemma base (x y : ℝ) :
    ∀ᶠ n in atTop, d.p.gap (d.v (d.foot n x)) (d.v (d.foot n y)) =
      unit n * (|x-y| * d.horizontal) := by
  filter_upwards [d.nearby x,d.nearby y] with n h g
  rw [d.line.distance h.1.le h.2.1.le g.1.le g.2.1.le,d.foot_difference,mul_assoc,horizontal]

lemma ground (x y : ℝ) :
    ∀ᶠ n in atTop, (d.zoom n).gap (x,0) (y,0) = |x-y| * d.horizontal := by
  filter_upwards [d.base x y] with n h
  rw [d.zoom_eq _ le_rfl le_rfl,mul_zero,← Tariff.gap_eq (d.vertical _).at_zero
    (d.vertical _).at_zero,h,inv_mul_cancel_left₀ (unit_pos _).ne']

lemma across (x y t : ℝ) (ht : 0 ≤ t) :
    ∀ᶠ n in atTop, (d.zoom n).gap (x,t) (y,t) ≤ |x-y| * d.horizontal := by
  filter_upwards [d.base x y,small t] with n h g
  have u := unit_pos n
  have v := mul_nonneg u.le ht
  have a := (d.vertical (d.foot n x)).joint (d.vertical (d.foot n y)) v g
  simp only [Tariff.gap_self, mul_zero, add_zero] at a
  rw [d.zoom_eq _ ht ht,inv_mul_le_iff₀ u,← h]
  exact a.trans (mul_le_of_le_one_left (d.p.gap_pos _ _) (sub_le_self _ v))


end
end Ledger.Fan
