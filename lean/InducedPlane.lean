import PlaneNorm

/- A normed plane together with the price inducing its distance. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

structure Stage where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  axis : E
  offset : E
  unit : ‖axis‖ = 1
  sep : ∀ x : ℝ, 1 ≤ ‖offset + x • axis‖
  spans : ∀ z : E, ∃ x t : ℝ, x • axis + t • offset = z
  price : Tariff E
  metric : ∀ a b : E, price.gap a b = dist a b

attribute [instance] Stage.group Stage.space

theorem NonTree.plane (w : NonTree) : Nonempty Stage := by
  obtain ⟨p,L,V,k,h,r⟩ := w.balanced
  let G := (h.normOf r).toNormedAddCommGroup
  let : NormedAddCommGroup XY := G
  let : SeminormedAddCommGroup XY := G.toSeminormedAddCommGroup
  let : Norm XY := G.toNorm
  let : Dist XY := G.toMetricSpace.toDist
  let : NormedSpace ℝ XY := ⟨by
    intro t a
    rw [Real.norm_eq_abs]
    exact (h.rescale a t).le⟩
  have en (a : XY) : ‖a‖ = p.gap a 0 := rfl
  have e : 0 < L := r.hpos
  let H := Flat.altitude L V k
  have g : 0 < H := div_pos (add_pos_of_pos_of_nonneg r.hpos r.nn) (mul_pos (sub_pos.mpr r.steep) r.rise)
  refine ⟨⟨XY,(L⁻¹,0),(0,H),?_,?_,?_,p,?_⟩⟩
  · rw [en]
    change p.gap (L⁻¹,0) (0,0) = _
    rw [h.horizontal,sub_zero,abs_of_pos (inv_pos.mpr e),inv_mul_cancel₀ e.ne']
  · intro x
    rw [en]
    change 1 ≤ p.gap (0+x*L⁻¹,H+x*0) 0
    rw [mul_zero,add_zero]
    exact h.offset r _
  · rintro ⟨x,t⟩
    refine ⟨x*L,t/H,?_⟩
    change (x*L*L⁻¹+(t/H)*0,x*L*0+(t/H)*H) = (x,t)
    rw [mul_zero,mul_zero,add_zero,zero_add,mul_inv_cancel_right₀ e.ne',div_mul_cancel₀ t g.ne']
  · intro a b
    rw [dist_eq_norm,en,h.sub]


end
end Ledger
