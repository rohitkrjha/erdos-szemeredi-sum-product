import ZoomLengths

/- The strict slope bound prevents a collapse in the rescaled limit. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Fan
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable (d : Fan)


lemma transverse (x y t s : ℝ) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∀ᶠ n in atTop, |t*d.height (d.foot n x)-s*d.height (d.foot n y)| ≤
      (d.zoom n).gap (x,t) (y,s) + d.k*|x-y| := by
  filter_upwards [d.nearby x,d.nearby y,small t,small s] with n hx hy hx' hy'
  have u := unit_pos n
  have m := GoodSlope.diff d.line hx hy
  rw [d.foot_difference] at m
  have b := d.p.gap_diff (d.ray (d.foot n x) (unit n*t)) d.z
    (d.ray (d.foot n y) (unit n*s)) d.z
  rw [(d.vertical _).to_end (mul_nonneg u.le ht) hx',
      (d.vertical _).to_end (mul_nonneg u.le hs) hy',d.p.gap_self,add_zero] at b
  rw [d.zoom_eq _ ht hs,height,height,← mul_le_mul_iff_right₀ u,mul_add,
    mul_inv_cancel_left₀ u.ne',← abs_of_pos u,← abs_mul,abs_of_pos u]
  obtain ⟨l,r⟩ := abs_le.mp b
  obtain ⟨j,k⟩ := abs_le.mp m
  apply abs_le.mpr
  constructor <;> linarith only [l,r,j,k]

lemma clamp (n : ℕ) (x t : ℝ) :
    (d.zoom n).gap (0,0) (x,t) = (d.zoom n).gap (0,0) (x,max t 0) := by
  simp [zoom,Tariff.scale_gap,Tariff.pull_gap,place]

lemma limited : Limited d.zoom atTop := by
  apply Limited.basepoint (0,0)
  rintro ⟨x,t⟩
  let u := max t 0
  refine ⟨|0-x| * d.horizontal + |0-u| * (d.horizontal + d.p.gap d.a d.z),?_⟩
  filter_upwards [d.ground 0 x,d.rise x 0 u le_rfl (le_max_right _ _)] with n h e
  rw [d.clamp]
  apply ((d.zoom n).gap_triangle _ (x,0) _).trans
  rw [h,e]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (d.line.from_point _ _) (abs_nonneg _))


end
end Ledger.Fan
