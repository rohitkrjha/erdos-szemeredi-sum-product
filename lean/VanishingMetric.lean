import ShorterBundle
import TariffMovement

/- A zero wire metric forces all prices to vanish. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable (p : Tariff S)
lemma bit_cost (a b : S) : p (just (bit a b)) = p.gap a b * log 2 :=
  p.edge_width _ _

lemma zero_of_gap (s : S) (h : ∀ t, p.gap t s = 0) (A : Menu S) : p A = 0 := by
  obtain ⟨x,_,e⟩ := p.attained A
  rw [e]
  refine Tile.cases x ?_
  intro W
  have k := p.star W s (D:=W.B.finite_supp.toFinset) (by simp)
  rw [Finset.sum_eq_zero (fun t _ => h t),zero_mul] at k
  exact le_antisymm k (p.cost_pos W)

lemma gap_of_zero (h : ∀ A, p A = 0) (s t : S) : p.gap s t = 0 := by
  have g := p.bit_cost s t
  rw [h] at g
  exact (mul_eq_zero.mp g.symm).resolve_right (Real.log_pos (by norm_num)).ne'

lemma all_zero (s : S) (h : ∀ A, p A = 0) :
    ∃ q : Tariff (Option S), (∀ A, q (send some A) = p A) ∧
      ∀ a b, q.gap (some a) none = p.gap a b / 2 ∧ q.gap none (some b) = p.gap a b / 2 := by
  refine ⟨(p.pull (foldAt s)).scale 0 le_rfl,by simp [h],fun a b => ?_⟩
  simp [scale_gap,p.gap_of_zero h]

end
end Ledger.Tariff
