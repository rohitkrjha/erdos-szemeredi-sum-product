import MonomialEvaluation
import RationalNodes

/- Taking a constant term costs only a linear number of summands in the tensor exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S X I J : Type} {U V : Pack S} {n m : ℕ}

structure Degenerates (U V : Pack S) where
  a : V.X → ℚ
  w : V.X → ℕ
  initial (x : V.X) : V.rat x = a x * if w x = 0 then 1 else 0
  restrict (r : ℚ) : 0 < r → U.B.Res U.rat V.B (fun x => a x * r ^ w x)

lemma Degenerates.pieces (h : Degenerates U V) (hw : ∀ x, h.w x ≤ m) (n : ℕ) :
    Pieces ((just (Tile.make V))^n) ((just (Tile.make U))^n) (↑(n*m + 1 : ℕ)) := by
  obtain ⟨b,hb⟩ := extract (n*m) 0
  rw [← map_pow,show Tile.make V ^ n = Tile.make (Pack.block V.B V.live n) from
    (Tile.block V.B V.live n).symm]
  apply Pieces.choice
  rw [V.power_rat]
  refine ⟨Fin (n*m + 1),inferInstance,
    fun i x => b i * tpow (fun y => h.a y * node i ^ h.w y) n x,by simp,
    fun i => (power_built (h.restrict _ (node_pos i)) n).scale _,?_⟩
  change tpow V.rat n = ∑ i : Fin (n*m+1), (fun x : Fin n → V.X =>
    b i * tpow (fun y => h.a y * node i ^ h.w y) n x)
  funext x
  have hu : ∑ i, h.w (x i) ≤ n*m := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hw (x i))
  rw [show V.rat = _ from funext h.initial,initial_product,← hb _ hu,Finset.mul_sum]
  simp only [Finset.sum_apply,monomial_product]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma linear_bound (n m : ℕ) : (↑(n*m+1 : ℕ):ℝ) ≤ ((n:ℝ)+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have a := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (n:ℝ)+1)
    push_cast at a ⊢
    exact le_trans (by nlinarith [show 0 ≤ (m:ℝ)*n*n by positivity]) a

lemma Degenerates.le (h : Degenerates U V) (p : Tariff S) : p.cost V ≤ p.cost U := by
  obtain ⟨m,hm⟩ := (Set.finite_range h.w).bddAbove
  apply p.order
  apply compare_expansions
  intro δ hd
  obtain ⟨n,u,e⟩ := Menu.subexp hd _ (Nat.succ_pos m)
  refine ⟨n,u,(h.pieces (m:=m+1) (fun x => Nat.le_succ_of_le (hm ⟨x,rfl⟩)) n).bigger ?_⟩
  exact (linear_bound n _).trans e


end
end Ledger
