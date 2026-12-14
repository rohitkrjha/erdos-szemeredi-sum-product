import SquareOffers

/- The four-point inequality would simulate a pair of crossing wires by the two adjacent pairings. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

lemma price (p : Tariff Site) (s t : Site) : p.tile (edge s t) = p.gap s t * log 2 :=
  p.edge_width _ _

lemma simulated (h : ¬ NonTree) : Sim (just cross) offers := by
  apply Compare.sim
  apply compare_of_prices
  intro p hp
  let q := Tariff.fromPrice hp
  have k : ¬ BadFour q 0 1 2 3 := fun e => h ⟨_,q,_,_,_,_,e⟩
  unfold BadFour at k
  have m := mul_le_mul_of_nonneg_right (le_of_not_gt k) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rw [max_mul_of_nonneg _ _ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
    q.gap_swap 0 3,q.gap_swap 2 1] at m
  change q.tile cross ≤ q offers
  rw [cross,offers,horiz,vert,q.either]
  change _ ≤ max (q.tile (edge 0 1 * edge 2 3)) (q.tile (edge 1 2 * edge 0 3))
  simp only [q.tile_mul,price]
  rw [q.gap_swap 0 3,add_comm (q.gap 1 2 * log 2)]
  simpa only [add_mul] using m

lemma offered (h : ¬ NonTree) (ε : ℝ) (hε : 0 < ε) (a : ℕ) :
    ∃ D, Valid D offers ∧ ∃ b, ∀ᶠ n : ℕ in atTop,
      Approx D n (target n).B (target n).x (a*n) (b*n) (exp (ε*n)) := by
  let E : Finset (ℕ × Tile Site) := {(1,cross)}
  have he : Valid E (just cross) := by
    intro d k
    rw [Finset.mem_singleton.mp k]
    simp
  obtain ⟨D,u,b,r⟩ := simulated h E he ε hε a
  refine ⟨D,u,b,?_⟩
  filter_upwards [r] with n hn
  apply hn
  rw [outputs_pack,← cross_power]
  have m := (Word.take (D:=E) (Finset.mem_singleton_self (1,cross))).power n
  rwa [Nat.mul_one] at m


end
end Ledger.Square
