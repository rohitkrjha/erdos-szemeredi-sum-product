import CrossingProof.CutGoal
import CrossingProof.NumericalLayer

/- Chapter 8. §8.4. The edge colors at each endpoint recover the name of its part. These data must certify the partition even on assemblies whose numerical contraction vanishes. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}

structure CutDeck (b : ℕ) (D : Type) (rate cap : ℕ) extends Deck b D where
  Id : Type
  name : R → Id
  part : R → Id
  peer : K → Id
  own : ∀ r i, peer (sock r i).1 = part r
  guarantee {V : Type} [Finite V] {x : Fin b → Bool} {f : V → R}
      (v : toKnit.Valid x (Multiset.tab f)) {G : Map V} (h : G.Match (onPorts sock f)) :
    Injective (name ∘ f) ∧ Cut G (name ∘ f) (part ∘ f) rate cap

structure Ready (L : CutDeck b D rate K) (w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : L.Cfg x) : c.rows.card ≤ n
  heat : ∀ r, L.heat r ≤ K
  charge : ∀ r d, |L.charge r d| ≤ Z
  vocabulary : (Nat.card L.R + 2)^K ≤ 2^w
  small : ∀ r, (L.rule r).Small ((K+1)*(2*w))
  clean : ∀ r, L.heat r = 0 → (L.rule r).Small (2*w)
  states : ∀ r, Nat.card (L.rule r).state ≤ 2^((L.heat r+1)*w)

namespace CutDeck
variable (L : CutDeck b D rate K)
def outer (s : Socket L.K) := L.peer s.1 ≠ L.peer s.2
lemma outer_iff {V : Type} {G : Map V} {f : V → L.R} (hm : G.Match (onPorts L.sock f))
    (d : Dart V) :
    L.outer (onPorts L.sock f d) ↔ L.part (f d.1) ≠ L.part (f (G.flip d).1) := by
  unfold outer
  rw [← show (onPorts L.sock f (G.flip d)).1 = (onPorts L.sock f d).2 from congrArg Prod.fst (hm d)]
  simp only [onPorts,own]
end CutDeck

end SumProductProof.Grammar

end

