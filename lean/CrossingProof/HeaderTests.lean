import CrossingProof.GuessTotals

/- Chapter 8. §8.7. The header must report the true number of occupied slots and the exact group exponent. The nonempty test is separate from the support, which can be empty. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable {σ : Type} {D : Signals σ} {v : σ → B.Pad} {m : Len s} {f : σ → B.Field m}
variable [s.Ample]

lemma nonempty_test (a : B.padCode.Easy (smallArity s) D 0 v) :
    Test (smallArity s) D (s.B (10^17)) (fun t => Slots.contents (v t) ≠ 0) := by
  have e := (B.card_digits a).eq (Digits.const (k:=0) 0) (width s) (fun t => B.card_bound _)
    (fun _ => Nat.zero_le _)
  refine (e.not.congr (by simp)).mono ?_
  unfold width
  polycost s

lemma count_test (a : B.padCode.Easy (smallArity s) D 0 v)
    (b : (B.fieldCode m).Easy (smallArity s) D 0 f) :
    Test (smallArity s) D (s.B (10^17)) (fun t =>
      (f t).1.2.1.val = (Slots.contents (v t)).card) := by
  have e (t) : ((f t).1.2.1.val : ℤ).natAbs ≤ 2^(width s) := by
    rw [Int.natAbs_natCast]
    exact (Nat.le_of_lt_succ (f t).1.2.1.isLt).trans ((one_field s).trans
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans (amount_room s)))
  refine ((b.fst.snd.fst.fin_val.cast.eq (B.card_digits a) (width s) e
    (fun _ => B.card_bound _)).congr (by simp)).mono ?_
  unfold width
  polycost s

lemma exponent_test (a : B.padCode.Easy (smallArity s) D 0 v)
    (b : (B.fieldCode m).Easy (smallArity s) D 0 f) :
    Test (smallArity s) D (s.B (10^17)) (fun t =>
      (f t).1.2.2.val = B.A.exponent (Slots.contents (v t))) := by
  refine (b.fst.snd.snd.signed_val.eq (B.exp_digits a) (width s)
    (fun t => (f t).1.2.2.property) (fun _ => (B.group_abs (B.occupied_size _)).1)).mono ?_
  unfold width
  polycost s

end SumProductProof.Second.Book

end

