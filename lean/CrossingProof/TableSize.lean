import CrossingProof.ChoosePatches

/- Chapter 8. §8.4. The magnitude of an old or new open count is bounded by the number of local state vectors. The same power of two also bounds the number of alternatives. -/
set_option autoImplicit false
set_option maxHeartbeats 1720000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Correct

open CutDeck
variable {p : Params} {D : Type} {b w Z n : ℕ} {U : CutDeck b D p.rate p.K}
variable {G : CostGate D} {A : U.Catalog (Extended D)} (h : p.Correct w Z n G A)
include h

omit h in
lemma factor_bound {s : ℕ} (W : Window b s) (r : W.V → LocalRule)
    (a : ∀ v, (r v).Small (p.bits w)) (n : Nat.card W.V ≤ 12*p.K) (y) :
    |W.part r y| ≤ 2^(p.C * patchBits w) := by
  apply (Map.abs_partition_le _ _ _ _ a).trans
  apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
  rw [bits,mul_right_comm]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ n).trans (by unfold C; omega))

lemma factor_old (d : U.Desc) (y) : |d.value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound (p:=p) d.W d.rule (fun v => p.wide h.ready (d.row v))
    ((d.card.trans_le d.small).trans (by omega)) y

lemma factor_alt (d : U.Desc) (i : A.J d) (y) :
    |(A.alt d i).value y| ≤ 2^(p.C * patchBits w) :=
  factor_bound _ _ (h.alt d i).small ((h.alt d i).size.trans (Nat.mul_le_mul_left _ d.small)) y

lemma factor_count (d : U.Desc) : Fintype.card (A.J d) ≤ 2^(p.C * patchBits w) := by
  rw [Fintype.card_fin]
  exact (h.count d).trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by unfold C; omega)))

end SumProductProof.Grammar.Params.Correct

end

