import FourPointSlack

/- A normalized four-site witness can be extracted from the existential definition alone. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise

theorem NonTree.four (h : NonTree) :
    ∃ p : Tariff (Fin 4), p (Menu.base (Fin 4)) = 1 ∧
    max (p.gap 0 1 + p.gap 2 3) (p.gap 0 3 + p.gap 2 1) < p.gap 0 2 + p.gap 1 3 := by
  obtain ⟨S,q,a,x,b,y,k⟩ := h
  let p := q.pull ![a,x,b,y]
  have f : BadFour p 0 1 2 3 := by
    unfold BadFour p
    simp only [Tariff.pull_gap]
    exact k
  have pos : 0 < p (Menu.base (Fin 4)) := by
    let A := Menu.just (Tile.edge (0:Fin 4) 2 (Fin 2))
    have u : 0 < p A := by
      change 0 < p.tile (Tile.edge 0 2 (Fin 2))
      rw [p.edge_width]
      exact mul_pos f.positive (Real.log_pos (by norm_num))
    obtain ⟨n,hn⟩ := Menu.compare_cap A
    have e := u.trans_le (p.order hn)
    rw [p.power] at e
    exact pos_of_mul_pos_right e (by positivity)
  let c := (p (Menu.base (Fin 4)))⁻¹
  have hc : 0 < c := inv_pos.mpr pos
  refine ⟨p.scale c hc.le,inv_mul_cancel₀ pos.ne',?_⟩
  simp only [Tariff.scale_gap,← mul_add,← mul_max_of_nonneg _ _ hc.le]
  exact mul_lt_mul_of_pos_left f hc


end
end Ledger
