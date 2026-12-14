import WireGeometry
import MoveOneSite

/- Movement bound in terms of the sum of displacement lengths. -/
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

variable (p : Tariff S) {f g : R → S} (W : Pack R) {D : Finset R}

lemma one_move (r : R) (h : ∀ i ∈ W.B.supp, i ≠ r → f i = g i) :
    (p.pull g).cost W ≤ (p.pull f).cost W + p.gap (f r) (g r)*log (Nat.card W.X) := by
  have hr := W.B.relocate W.x r h
  have t := p.contract hr
  rw [p.product] at t
  change p.val (W.send g).B (W.send g).x ≤ p.val (W.send f).B (W.send f).x +
    p.val (Pack.line (f r) (g r) W.X).B (Pack.line (f r) (g r) W.X).x at t
  rw [p.known,p.known,p.known,
    ← WithBot.coe_add,WithBot.coe_le_coe] at t
  rw [pull_cost,pull_cost,← p.edge_cost]
  exact t

lemma move (h : ∀ i ∈ W.B.supp, i ∉ D → f i = g i) :
    (p.pull g).cost W ≤ (p.pull f).cost W +
      (∑ i ∈ D, p.gap (f i) (g i)) * log (Nat.card W.X) := by
  induction D using Finset.induction_on generalizing g with
  | empty =>
    have e : W.B.map f = W.B.map g := by
      ext s x y
      exact ⟨fun a i hi => by
        by_cases k : i ∈ W.B.supp
        · exact a i ((h i k (by simp)).trans hi)
        exact W.B.outside k _ _,fun a i hi => by
        by_cases k : i ∈ W.B.supp
        · exact a i ((h i k (by simp)).symm.trans hi)
        exact W.B.outside k _ _⟩
    simp [Pack.send,e]
  | @insert j D hj ih =>
    let z := Function.update g j (f j)
    have a : ∀ i ∈ W.B.supp, i ∉ D → f i = z i := by
      intro i hi hi'
      by_cases t : i = j
      · simp [z,t]
      simp [z,t,h i hi (by simp [t,hi'])]
    have m : ∀ i, i ≠ j → z i = g i := fun i k => Function.update_of_ne k _ _
    have u := p.one_move W (f:=z) (g:=g) j (fun i _ => m i)
    have r := ih a
    have e : (∑ i ∈ D, p.gap (f i) (z i)) = ∑ i ∈ D, p.gap (f i) (g i) :=
      Finset.sum_congr rfl fun i hi => by rw [m i (ne_of_mem_of_not_mem hi hj)]
    rw [e] at r
    rw [show z j = f j from Function.update_self ..] at u
    rw [Finset.sum_insert hj,add_mul]
    linarith only [r,u]

lemma zero_moves (h : ∀ i ∈ W.B.supp, p.gap (f i) (g i) = 0) :
    (p.pull g).cost W = (p.pull f).cost W := by
  let D := W.B.finite_supp.toFinset
  have d (i : R) : i ∈ D ↔ i ∈ W.B.supp := Set.Finite.mem_toFinset _
  have z {u v : R → S} (k : ∀ i ∈ W.B.supp, p.gap (u i) (v i) = 0) :
      (p.pull v).cost W ≤ (p.pull u).cost W := by
    have t := p.move W (f:=u) (g:=v) (D:=D) (fun i hi hn => (hn ((d i).mpr hi)).elim)
    rw [Finset.sum_eq_zero (fun i hi => k i ((d i).mp hi)),zero_mul,add_zero] at t
    exact t
  exact le_antisymm (z h) (z fun i hi => (p.gap_swap ..).trans (h i hi))

end
end Ledger.Tariff
