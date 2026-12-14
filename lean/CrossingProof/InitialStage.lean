import CrossingProof.PanelPlan
import CrossingProof.InitialProduct
import CrossingProof.PanelContract
import CrossingProof.FourFields

/- Chapter 8. §8.4. The inductive assertion quantifies over all test tuples with repetitions, all bit assignments and all nonpositive external exponents. The initial lower bound is vacuous. -/
set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

variable (p : Params) (m z t : ℕ) (s : Scale)
variable {X : Type} {b : X → ℕ} (S : ∀ a, Slab (b a))

structure Stage (r : ℕ) where
  D : Type
  [finite : Finite D]
  dim_le : Nat.card D ≤ dim r
  G : CostGate D
  ok : GateOK G s.D
  U : ∀ a, Kit (b a) D
  well : ∀ a, Well (U a) p.K (width t s r) (p.cap t s r) (area m s r)
  invariant {I : Type} [Fintype I] (a : I → X) (h : ∑ i, b (a i) ≤ terminals z s)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
    Near (err (p.quota z s r)) ((2:ℝ)^j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
      (bundleValue (fun i => U (a i)) G x j) ∧
    Budgeted (fun i => U (a i)) G x j p.q (p.quota z s r)
      (if r = 0 then fun _ => True else fun v => -(s.D:ℤ) ≤ v)

attribute [instance] Stage.finite

namespace Plan
variable {S}
variable {p m z t s} {e : ℕ} (π : p.Plan m z t s e)
include π

lemma start (hb : ∀ x, 0 < b x) (hs : ∀ x, (S x).Small (s.B m) (s.B t)) :
    Nonempty (p.Stage m z t s S 0) := by
  refine ⟨{
    D := Unit
    dim_le := by simp [dim]
    G := Init.gate
    ok := ⟨fun _ => by simp [Init.gate],fun _ => by simp [Init.gate],rfl,rfl⟩
    U := fun x => Init.kit (S x) (hb x) (hs x)
    well := ?_
    invariant := ?_ }⟩
  · intro x
    simpa [width,area] using
      Init.well (K:=p.K) (Z:=p.cap t s 0) (S x) (hb x) (hs x) π.initial
  intro I _ a h x j hj
  constructor
  · rw [Init.bundle _ _ _ hj]
    exact (Near.refl _).mono (err_nonneg _)
  exact Init.budgeted _ _ _ ((Nat.mul_le_mul_right _ h).trans π.quota_start) (by simp)
end Plan

end SumProductProof.Grammar.Params

end

