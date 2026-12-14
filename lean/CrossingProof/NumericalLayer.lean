import CrossingProof.LiftFiber
import CrossingProof.Weights
import CrossingProof.PortCounts

/- Chapter 8. §8.4. Separate the structural label from a numerical state. Each local choice supplies exactly one message on each port. Matching means the two layers match independently. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

structure Deck (b : ℕ) (D : Type) extends Knit b D where
  rule : R → LocalRule
  cheap : ∀ r s, |(rule r).wt s| ≤ 1

namespace Deck
variable {b : ℕ} {D V : Type} {x : Fin b → Bool} (L : Deck b D)

def full : Kit b D where
  R := (r : L.R) × (L.rule r).state
  terminal r := L.terminal r.1
  bit r := L.bit r.1
  pos := L.pos
  K := L.K × ℕ
  sock r i := Socket.pair (L.sock r.1 i) ((L.rule r.1).msg r.2 i)
  charge r := L.charge r.1
  heat r := L.heat r.1
  wt r := (L.rule r.1).wt r.2
  cheap r := L.cheap _ _
  sound {V} _ ne G f h a := by
    let g (v : V) := (f v).1
    have hg : G.Match (onPorts L.sock g) := fun d => (Socket.pair_swap.mp (h d)).1
    obtain ⟨inj,p⟩ := L.sound ne G g hg (by simpa [g] using a)
    exact ⟨fun _ _ e => inj (congrArg (fun s => (s.1.1,s.2.1)) e),p⟩

def proj : L.full.toKnit.Proj L.toKnit where
  forget r := r.1
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible h := (Socket.pair_swap.mp h).1

lemma match_full {G : Map V} {f : V → L.full.R} :
    G.Match (onPorts L.full.sock f) ↔
      G.Match (onPorts L.sock fun v => (f v).1) ∧
      G.Match (LocalRule.messages (fun v => L.rule (f v).1) (fun v => (f v).2)) :=
  ⟨fun h => ⟨fun d => (Socket.pair_swap.mp (h d)).1,fun d => (Socket.pair_swap.mp (h d)).2⟩,
    fun ⟨h,g⟩ d => Socket.pair_swap.mpr ⟨h d,g d⟩⟩

def weight (c : L.Cfg x) := ∑ᶠ u : {u // L.proj.cfg u = c}, L.full.weight u.val.rows
lemma lift_weight {c : L.Cfg x} (h : L.weight c ≠ 0) : ∃ u, L.proj.cfg u = c := by
  by_contra! no
  have : IsEmpty {u // L.proj.cfg u = c} := ⟨fun u => no u.val u.property⟩
  exact h (by simp [weight,finsum_eq_sum_of_fintype])
end Deck

end SumProductProof

end

