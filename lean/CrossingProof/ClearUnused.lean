import CrossingProof.SmallOutputs

/- Chapter 8. §8.7. Fill each missing destination by a fixed coordinate and set its charge to zero. This changes no total, including when another occupied destination equals the fixed coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

namespace Channels
variable [Nonempty C] (v : Channels s x c 11)

def realDst (i : v.I) (r : X) := (v.dest i r).getD (Classical.arbitrary C)
def realAmt (i : v.I) (r : X) := if (v.dest i r).isSome then v.value i r else 0

lemma real_net (r : X) : v.net r = ∑ i, postAt (v.realDst i r) (v.realAmt i r) := by
  refine Finset.sum_congr rfl ?_
  intro i _
  unfold realDst realAmt give
  cases v.dest i r <;> simp

omit [Nonempty C] in
lemma real_small (i : v.I) (r : X) : (v.realAmt i r).natAbs ≤ 2^(fields s) := by
  unfold realAmt
  split
  · exact (v.bound i r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))
  exact Nat.zero_le _

variable [s.Ample]
lemma real_easy (i : v.I) :
    c.Easy (fan s) x.src (s.B 2000000) (v.realDst i) := by
  intro j
  have a := v.access i
  refine ((Bit.ite a.isSome.test (a (.inr j))
    (Bit.const (k:=0) (c.val (Classical.arbitrary C) j))).mono ?_).congr ?_
  · unfold fee
    polycost s
  intro r
  unfold realDst
  cases v.dest i r <;> rfl

omit [Nonempty C] in
lemma real_digits (i : v.I) :
    Digits (fan s) x.src (s.B 2000000) (v.realAmt i) := by
  refine (Digits.ite (v.access i).isSome.test (v.digits i) (Digits.const (k:=0) 0)).mono ?_
  unfold fee
  polycost s
end Channels

end SumProductProof.Second

end

