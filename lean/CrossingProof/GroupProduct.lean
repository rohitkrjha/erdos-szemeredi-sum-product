import CrossingProof.GuessOrder

/- Chapter 8. §8.7. Evaluate the product of signs, using weight one on the empty slots. Zero among the occupied slots is allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


lemma weight_le (u : Option B.A.Row) : (u.elim 1 B.A.weight).natAbs ≤ 1 := by
  cases u with
  | none => exact le_rfl
  | some r =>
    have h := B.A.weight_bound r
    rw [← Int.natCast_natAbs] at h
    exact Int.ofNat_le.mp h

lemma product_le {m : Len s} (u : B.Witness m) : |B.weight u| ≤ 1 := by
  rw [weight,Soup.weights,Slots.prod_contents,Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (B.weight_le _)

variable [s.Ample]
lemma weight_digits (m : Len s) :
    Digits (smallArity s) (B.witnessCode m).src (s.B (10^16)) B.weight := by
  have a := (Easy.id (w:=smallArity s) (k:=0) (B.witnessCode m)).val.snd
  have b (i : Index s) := optional_digits B.fmt.wt_bits (a.apply i) 1
  refine ((Digits.prod_sign Finset.univ (fun i _ => b i) (fun _ _ _ => B.weight_le _)).congr ?_).mono ?_
  · intro t
    rw [weight,Soup.weights,Slots.prod_contents]
    rfl
  rw [Finset.card_univ,Fintype.card_fin]
  unfold groupCap bitBudget
  polycost s

end SumProductProof.Second.Book

end

