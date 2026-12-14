import EvenFork
import ManyDecompositions

/- Fix the split after budgeting the width cost and before choosing either mesh. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S X Y : Type} [Finite X] [Finite Y] {P : Board S X} {p : Tariff S}
  {x y z : X → ℤ} {a b c d : ℝ} {n m k : ℕ}

theorem failed_test [Nonempty S] (h : ¬ Tested p.book) :
    ∃ T : Pack S, Nonempty (Fork p T) := by
  obtain ⟨D,a,hd,_,e⟩ := many_splits h
  obtain ⟨k,hk⟩ := exists_nat_gt (2*a+3)
  let c := 10 + 2*p.tile (flag D)
  have hc : 0 ≤ c := by have := p.tile_pos (flag D);unfold c; positivity
  obtain ⟨n,b⟩ := exists_nat_gt (max 3 (max (10+p.tile (flag D)+c*(k-1:ℝ)) (200+2*log 2)))
  have hn := (le_max_left _ _).trans b.le
  have z := (le_max_right ..).trans b.le
  have f := (le_max_right ..).trans z
  have g : 0 < n := by exact_mod_cast (lt_of_lt_of_le (by norm_num : (0:ℝ)<3) hn)
  obtain ⟨u⟩ := e _ g
  apply u.fork hd hn hc le_rfl ((le_max_left ..).trans z)
  · linarith only [f]
  linarith only [mul_le_mul_of_nonneg_left hk.le (Nat.cast_nonneg n),f]


end
end Ledger
