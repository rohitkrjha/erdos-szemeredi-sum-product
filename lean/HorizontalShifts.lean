import RayDeficit

/- Horizontal shifts make the distance defect of every fixed interval tend to zero. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.HalfPlane
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {L V k : ℝ} {p : Tariff XY} {x y t s : ℝ}

def shift (r : ℝ) (z : XY) : XY := (r+z.1,max z.2 0)

lemma goes (x : ℝ) : Tendsto (fun r : ℝ => r+x) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b-x)] with r h
  linarith

variable (h : HalfPlane p L V k)
include h

lemma limited : Limited (fun r => p.pull (shift r)) atTop := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  refine ⟨|a-c| * L + |max b 0 - max d 0| * V, Eventually.of_forall fun r => ?_⟩
  simpa only [Tariff.pull_gap,shift,add_sub_add_left_eq_sub] using
    h.manhattan (r+a) (r+c) (max b 0) (max d 0) (le_max_right _ _) (le_max_right _ _)

lemma closes {q : Tariff XY} {F : Filter ℝ} [F.NeBot] (g : F ≤ atTop)
    (u : Approaches (fun r => p.pull (shift r)) F q) (hL : 0 ≤ L)
    (ht : 0 ≤ t) (e : x ≤ y) : q.gap (x,t) (y,t) = |x-y| * L := by
  have w := tendsto_atTop_ciSup (h.increasing ht) (h.bounded hL ht)
  have a := (w.comp ((goes y).mono_left g)).sub (w.comp ((goes x).mono_left g))
  let i := u.gap (x,t) (y,t)
  rw [sub_self] at a
  apply le_antisymm
  · apply le_of_tendsto i
    refine Eventually.of_forall fun r => ?_
    simpa only [Tariff.pull_gap,shift,max_eq_left ht,add_sub_add_left_eq_sub] using
      h.horizontal (r+x) (r+y) t ht
  · apply sub_nonpos.mp
    apply le_of_tendsto_of_tendsto (i.const_sub _) a
    refine Eventually.of_forall fun r => ?_
    simpa only [Function.comp_apply,Tariff.pull_gap,shift,max_eq_left ht,add_sub_add_left_eq_sub,
      abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr e)] using
      price (L := L) (p := p) (t := t) (r+x) (r+y)


end
end Ledger.HalfPlane
