import CrossingProof.AreaDifference
import CrossingProof.IntegratedArea

/- Chapter 8. §8.3. If the disk identity holds, every flow integrates to a cut-face potential. The terminal correction fixes the integration constant. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable [NeZero b] [Fintype V]

lemma integrate (h : N.g.Disk N.boundary) {x} (hx : N.g.Flow N.boundary x) (a : ℚ) :
    ∃ c : N.faces, deriv c.val = x ∧ c.val (N.t 0) = a ∧ N.Follows c.val := by
  choose p hp using fun v => potential_exists _ (hx.sum v)
  let c (d : Dart V) := p d.1 d.2
  have hc (d : Dart V) : c (rot d)-c d = x d := hp d.1 d.2
  obtain ⟨z,hz⟩ := potential_exists _ (N.boundary_sum hx)
  let r (d : Dart V) := 2*c d+x d
  let s (i : Fin b) := 2*z i+x (N.t i)
  have ann (y : N.edges) (h0 : N.balance y = 0) : N.discrepancy r s y = 0 := by
    have hy := (N.balanced y).mpr h0
    have e := h _ (hx.pair hy)
    rw [N.inner_area x _ c (funext hc) hy,N.outer_area x _ z hz hy] at e
    exact sub_eq_zero.mpr e
  obtain ⟨f,ends,edge⟩ := N.potentials r s ann
  dsimp only [r,s] at ends edge
  let t (d : Dart V) := c d - f d.1/2 + (a-z 0)
  have mem : t ∈ N.faces := by
    intro d hd
    change t (rot (N.g.flip d)) = t d
    have u (d : Dart V) : (rot d).1 = d.1 := rfl
    simp only [t,u]
    linear_combination hc (N.g.flip d) - edge d / 2 + hx.neg d hd / 2
  have trace (i) : t (N.t i) = z i + (a-z 0) := by
    unfold t
    linear_combination ends i / 2
  have diff (d) : t (rot d)-t d = x d := by
    simpa [t,rot_apply] using hc d
  refine ⟨⟨t,mem⟩,funext diff,?_,?_⟩
  · change t (N.t 0) = a
    rw [trace]; ring
  intro i
  rw [face_apply,N.fixed]
  change t (rot (N.t i)) = t (N.t (i+1))
  linear_combination diff (N.t i) + trace i - trace (i+1) - hz i

lemma disk_iff :
    N.g.Disk N.boundary ↔ Surjective N.anchored ∧ ∀ c : N.faces, N.Follows c.val := by
  refine ⟨fun h => ?_,fun e => N.disk_of_surjective e.1 e.2⟩
  have full (z : LinearMap.ker N.balance × ℚ) :
      ∃ c, N.anchored c = z ∧ N.Follows c.val := by
    obtain ⟨c,d,v,o⟩ := N.integrate h ((N.balanced _).mpr z.1.property) z.2
    exact ⟨c,Prod.ext (Subtype.ext (Subtype.ext d)) v,o⟩
  constructor
  · intro z
    obtain ⟨c,hc,_⟩ := full z
    exact ⟨c,hc⟩
  intro c
  obtain ⟨t,ht,u⟩ := full (N.anchored c)
  exact N.anchored_injective ht ▸ u

end SumProductProof.Map.Euler.Net

end

