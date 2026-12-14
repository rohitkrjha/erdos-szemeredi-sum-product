import CrossingProof.GuessData

/- Chapter 8. §8.7. The packet test insists on nonzero totals in strictly increasing coordinate order, including the vacuous test at length zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable {σ : Type} {D : Signals σ} {v : σ → B.Pad} {m : Len s} {f : σ → B.Field m}
variable [s.Ample]

lemma order_test (b : (B.fieldCode m).Easy (smallArity s) D 0 f) :
    Test (smallArity s) D (s.B (10^17)) (fun t => B.ordered (m:=m) (f t).2) := by
  have r (i j : Fin m.val) := (Test.const (k:=0) (i < j)).imp
    ((b.snd.apply i).fst.order_lt (b.snd.apply j).fst)
  have z (i : Fin m.val) := ((b.snd.apply i).snd.signed_val.eq (Digits.const (k:=0) 0)
    (width s) (fun t => ((f t).2 i).2.property) (fun _ => Nat.zero_le _)).not
  refine (((Test.all (fun i => Test.all (r i))).and (Test.all z)).congr ?_).mono ?_
  · intro t
    exact ⟨fun p => ⟨fun _ _ e => p.1 _ _ e,p.2⟩,fun p => ⟨fun _ _ e => p.1 e,p.2⟩⟩
  rw [Nat.card_fin]
  have x : m.val ≤ s.B listDegree := Nat.le_of_lt_succ m.isLt
  have c := B.fmt.coord_len
  unfold shortWidth at c
  unfold width
  polycost s

end SumProductProof.Second.Book

end

