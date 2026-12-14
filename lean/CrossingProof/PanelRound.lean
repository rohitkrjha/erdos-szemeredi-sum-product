import CrossingProof.TupleLimit
import CrossingProof.TupleEstimate
import CrossingProof.StructuralCount
import CrossingProof.BundleFiber
import CrossingProof.UpdatedWell

/- Chapter 8. §8.4. Restrict to accepted structural tuples under the volume ceiling. Both sums vanish off this set, for different reasons. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Step

open CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D)) {x : ∀ i, Fin (b i) → Bool}
variable {c : ∀ i, (L i).Cfg (x i)} (P : ∀ i, (L i).Exhibit (c i))
variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]
variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h

omit h in
lemma sum_near {Y : Type} [Fintype Y] {f g : Y → ℝ} {n m k : ℕ} (B : Finset Y)
    (a : ∀ y, y ∉ B → f y = 0) (b : ∀ y, y ∉ B → g y = 0)
    (t : ∀ y ∈ B, Near (err n) (f y) (g y)) (card : B.card ≤ 2^k) (cost : k+m ≤ n) :
    Near (err m) (∑ y, f y) (∑ y, g y) := by
  rw [← Finset.sum_subset B.subset_univ (fun y _ => a y),
    ← Finset.sum_subset B.subset_univ (fun y _ => b y)]
  exact Near.sum_budget t card cost

theorem near {Q : ℤ → Prop} (hw : 0 < w) (ht : ∑ i, b i ≤ N) (hg : GateOK G S)
    (hb : Budgeted (fun i => (L i).full) G x j p.q N Q) :
    Near (err (2*N)) (bundleValue (fun i => (L i).full) G x j)
      (bundleValue (fun i => (A i).output.full) (p.gate w N G) x j) := by
  rw [Deck.bundle_eq,Deck.bundle_eq,sum_pi_fiber (fun i => (A i).back)]
  let B := Finset.univ.filter (fun u : ∀ i, (L i).Cfg (x i) =>
    G.Accept j (bill u) ∧ volume p.q u ≤ N)
  have mem (u) : u ∈ B ↔ G.Accept j (bill u) ∧ volume p.q u ≤ N := by simp [B]
  have count := Ready.count (fun i => (h i).ready) p.qpos p.kpos hw ht B
    (fun v e => ((mem v).mp e).2)
  have slack : 2*w*N + 2*N ≤ 4*patchBits w*N := by
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ (by unfold patchBits; omega)
  refine sum_near B ?_ ?_ ?_ count slack
  · intro v e
    unfold CostGate.coeff
    split
    next a =>
      have z : ∏ i, (L i).weight (v i) = 0 := by
        by_contra g
        exact e ((mem v).mpr ⟨a,hb.on_deck v a g⟩)
      rw [z,Int.cast_zero,mul_zero]
    exact zero_mul _
  · intro v e
    refine Finset.sum_eq_zero fun u _ => ?_
    unfold CostGate.coeff
    split
    next a => exact (e ((mem v).mpr (descend h u a))).elim
    exact zero_mul _
  intro v e
  obtain ⟨a,r⟩ := (mem v).mp e
  exact fiber (fun i => choice (exhibit (v i))) h hw hg a r

end SumProductProof.Grammar.Step

end

