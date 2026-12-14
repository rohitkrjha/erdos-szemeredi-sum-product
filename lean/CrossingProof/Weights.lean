import CrossingProof.RecordSystem
import CrossingProof.LocalTables

/- Chapter 8. §8.4. A panel with signed states, a record system with weights, and the common additive tests used to evaluate a tuple with external shift j. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

structure Slab (b : ℕ) where
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool
attribute [instance] Slab.finite

namespace Slab
variable {b : ℕ} (s : Slab b)
structure Small (n w : ℕ) : Prop where
  size : Nat.card s.V ≤ n
  small : ∀ v, (s.rule v).Small w

lemma Small.mono {n w a k : ℕ} {s : Slab b} (h : s.Small n w) (i : n ≤ a) (j : w ≤ k) :
    s.Small a k := ⟨h.size.trans i,fun v => (h.small v).mono j⟩

def value (x : Fin b → Bool) : ℤ :=
  ∑ᶠ u : ∀ v, (s.rule v).state,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        (∀ v i, s.terminal v = some i → s.bit v (u v) = x i) then
      ∏ᶠ v, (s.rule v).wt (u v) else 0
end Slab

structure Kit (b : ℕ) (D : Type) extends Knit b D where
  wt : R → ℤ
  cheap : ∀ r, |wt r| ≤ 1

variable {D : Type}
def Kit.weight {b : ℕ} (L : Kit b D) (m : Multiset L.R) := (m.map L.wt).prod

structure CostGate (D : Type) where
  slope : D → ℤ
  limit : D → ℤ
  τ : D

def CostGate.Accept (C : CostGate D) (j : ℤ) (cost : D → ℤ) :=
  ∀ d, cost d + C.slope d * j ≤ C.limit d
def CostGate.exponent (C : CostGate D) (j : ℤ) (cost : D → ℤ) := j + cost C.τ
def CostGate.coeff (C : CostGate D) (j : ℤ) (cost : D → ℤ) : ℝ :=
  if C.Accept j cost then (2:ℝ)^C.exponent j cost else 0

variable {I : Type} [Fintype I] {b : I → ℕ}
def bundleValue (U : ∀ i, Kit (b i) D) (C : CostGate D)
    (x : ∀ i, Fin (b i) → Bool) (j : ℤ) : ℝ :=
  ∑ c : ∀ i, (U i).Cfg (x i),
    let cost := ∑ i, (U i).cost (c i).rows
    if C.Accept j cost then
      (2:ℝ)^C.exponent j cost * ((∏ i, (U i).weight (c i).rows : ℤ) : ℝ)
    else 0

namespace Grammar
structure Well {b : ℕ} (U : Kit b D) (K w Z n : ℕ) : Prop where
  size {x : Fin b → Bool} (c : U.Cfg x) : c.rows.card ≤ n
  heat : ∀ r, U.heat r ≤ K
  charge : ∀ r d, |U.charge r d| ≤ Z
  records : ∀ h, Nat.card {r // U.heat r ≤ h} ≤ 2^((h+1)*w)

lemma Well.card {b K w Z n : ℕ} {U : Kit b D} (h : Well U K w Z n) :
    Nat.card U.R ≤ 2^((K+1)*w) :=
  (Nat.card_le_card_of_injective (fun r => ⟨r,h.heat r⟩)
    (fun _ _ e => congrArg Subtype.val e)).trans (h.records K)
end Grammar

end SumProductProof

end

