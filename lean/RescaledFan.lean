import SegmentFan

/- Rescaling the distances and prices near an interior point on the base. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Fan
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable (d : Fan)

def horizontal : ℝ := d.p.gap d.a d.b
def height (x : ℝ) := d.p.gap (d.v x) d.z
def speed : ℝ := d.height d.t
lemma hpos : 0 < d.horizontal := d.long
lemma vpos : 0 < d.speed := d.inside.height d.line

def unit (n : ℕ) : ℝ := (1/2)^n
lemma unit_pos (n : ℕ) : 0 < unit n := by unfold unit;positivity
lemma vanishes : Tendsto unit atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def foot (n : ℕ) (x : ℝ) := d.t + unit n*x
def place (n : ℕ) (w : ℝ × ℝ) := d.ray (d.foot n w.1) (unit n*max w.2 0)
def zoom (n : ℕ) := (d.p.pull (d.place n)).scale (unit n)⁻¹ (inv_pos.mpr (unit_pos n)).le

lemma zoom_eq (n : ℕ) {x t y s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (d.zoom n).gap (x,t) (y,s) = (unit n)⁻¹ *
      d.p.gap (d.ray (d.foot n x) (unit n*t)) (d.ray (d.foot n y) (unit n*s)) := by
  simp only [zoom,Tariff.scale_gap,Tariff.pull_gap,place,max_eq_left ht,max_eq_left hs]

lemma small (t : ℝ) : ∀ᶠ n in atTop, unit n*t ≤ 1 := by
  have u : Tendsto (fun n => unit n*t) atTop (𝓝 0) := by simpa using vanishes.mul_const t
  exact u.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1))

lemma foot_limit (x : ℝ) : Tendsto (fun n => d.foot n x) atTop (𝓝 d.t) := by
  simpa only [zero_mul,add_zero,foot] using (vanishes.mul_const x).const_add d.t

lemma nearby (x : ℝ) : ∀ᶠ n in atTop,
    GoodSlope d.p d.a d.b d.z d.v d.k (d.foot n x) :=
  d.stable.persist d.line (d.foot_limit x)

lemma speed_limit (x : ℝ) : Tendsto (fun n => d.height (d.foot n x)) atTop (𝓝 d.speed) :=
  d.line.continuous_distance _ (d.foot_limit x) d.inside.1 d.inside.2.1

lemma foot_difference (x y : ℝ) (n : ℕ) :
    |d.foot n x-d.foot n y| = unit n * |x-y| := by
  rw [foot,foot,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (unit_pos n)]

end
end Ledger.Fan
