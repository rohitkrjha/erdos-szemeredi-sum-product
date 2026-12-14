import MovingPlacements

/- Jensen bounds for moving arbitrary placements, and scale invariance at a minimum. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}

lemma Isometric.interpolate (h : Isometric p) (f g : I → E) (A : Menu I) (ht : 0 ≤ t) (he : t ≤ 1) :
    p.pull (fun i => f i + t • g i) A ≤ (1-t)*p.pull f A + t*p.pull (fun i => f i + g i) A := by
  let u (r : ℝ) (i : I) := f i + r • g i
  obtain ⟨c,b⟩ := h.interval_bound f g A
  have m (x y : ℝ) (i : I) : u ((x+y)/2) i = (1/2 : ℝ) • (u x i + u y i) := by
    unfold u
    module
  refine convex_interval (G := fun r => p.pull (u r) A) ((p.pull f).positive _) ((p.pull _).positive _)
    ?_ ?_ b (fun x y _ _ _ => h.moving m _ x y) ht he
  · simp [u]
  simp [u]

lemma Isometric.contract (h : Isometric p) (A : Menu E) (ht : 0 ≤ t) (he : t ≤ 1) :
    p.pull (fun a => t • a) A ≤ t*p A := by
  have e : p.pull (fun _ : E => (0:E)) A = 0 :=
    Tariff.zero_of_gap _ 0 (fun i => by rw [Tariff.pull_gap,p.gap_self]) _
  have k := h.interpolate (fun _ : E => (0:E)) id A ht he
  simp only [id_eq,zero_add,e,mul_zero,show (fun i : E => i) = id from rfl,Tariff.pull_id] at k
  exact k

lemma Least.down (h : Least p) (ht : 0 < t) (he : t ≤ 1) (A : Menu E) :
    p.pull (fun a => t • a) A = t*p A := by
  let q := (p.pull (fun a => t • a)).scale t⁻¹ (inv_pos.mpr ht).le
  have m : Isometric q := by
    intro a b
    unfold q
    rw [Tariff.scale_gap,Tariff.pull_gap,h.metric,dist_eq_norm,dist_eq_norm,← smul_sub,
      norm_smul,Real.norm_eq_abs,abs_of_pos ht,inv_mul_cancel_left₀ ht.ne']
  have u : p = q := h.low q m fun B => (inv_mul_le_iff₀ ht).mpr (h.metric.contract B ht.le he)
  have b := congrArg (fun r : Tariff E => r A) u
  change p A = t⁻¹ * p.pull (fun a => t • a) A at b
  rw [b,mul_inv_cancel_left₀ ht.ne']


end
end Ledger
