import CrossingProof.GuessOrder

/- Chapter 8. §8.7. Sum one for each occupied position and zero for a padded slot. The exponent and product of weights use the original signed values on exactly the same positions. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable {σ : Type} {D : Signals σ} {v : σ → B.Pad} {m : Len s} {f : σ → B.Field m}
variable [s.Ample]

lemma card_bound (v : B.Pad) :
    ((Slots.contents v).card : ℤ).natAbs ≤ 2^(width s) := by
  rw [Int.natAbs_natCast]
  exact (B.occupied_size v).trans ((one_field s).trans
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans (amount_room s)))

lemma card_digits (a : B.padCode.Easy (smallArity s) D 0 v) :
    Digits (smallArity s) D (s.B (10^16)) (fun t => ((Slots.contents (v t)).card : ℤ)) := by
  have eq (t) : (∑ i, (v t i).elim (0:ℤ) (fun _ => 1)) = ((Slots.contents (v t)).card : ℤ) := by
    rw [Slots.card_contents,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => by cases v t j <;> simp)
  have g (i : Index s) :=
    optional_digits (c:=B.fmt.row) (Digits.const (k:=0) 1) (a.apply i) 0
  refine ((Digits.sum Finset.univ (fun i _ => g i) (width s)
    (fun t => by rw [eq]; exact B.card_bound _)).congr eq).mono ?_
  rw [Finset.card_univ,Fintype.card_fin]
  unfold groupCap width
  polycost s

lemma exp_digits (a : B.padCode.Easy (smallArity s) D 0 v) :
    Digits (smallArity s) D (s.B (10^16)) (fun t => B.A.exponent (Slots.contents (v t))) := by
  have g (i : Index s) := optional_digits B.fmt.exp_bits (a.apply i) 0
  simp only [Soup.exponent,Slots.sum_contents]
  refine (Digits.sum Finset.univ (fun i _ => g i) (width s) ?_).mono ?_
  · intro t
    rw [← Slots.sum_contents]
    exact (B.group_abs (B.occupied_size _)).1
  rw [Finset.card_univ,Fintype.card_fin]
  unfold groupCap width bitBudget
  polycost s

end SumProductProof.Second.Book

end

