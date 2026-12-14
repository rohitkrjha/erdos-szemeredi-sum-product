import CrossingProof.GuessData

/- Chapter 8. §8.7. Checking the binary format of the header, the vector of entries and the guessed rows uses a polynomial bound independent of the specific code and packet count. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


variable [s.Ample]
lemma fast_head : B.headCode.Fast (smallArity s) (s.B 600000) := by
  refine (B.key.prod ((fast_fin _).prod (fast_signed _))).mono ?_
  have a := count_len s
  unfold width
  polycost s

lemma fast_block : B.blockCode.Fast (smallArity s) (s.B 600000) := by
  refine (B.coord.prod (fast_signed _)).mono ?_
  unfold width
  polycost s

lemma fast_guess (m : Len s) : (B.guessCode m).Fast (smallArity s) (s.B (10^16)) := by
  have v := B.fast_head.prod (fast_pi_fin (fun _ : Fin m.val => B.fast_block))
  refine (v.prod (fast_pi_fin (fun _ : Index s => B.fmt.row_fast.option))).mono ?_
  have a : m.val ≤ s.B listDegree := Nat.le_of_lt_succ m.isLt
  unfold groupCap
  polycost s

lemma terminal_limit (m : Len s) : B.terminals m ≤ s.B (10^16) := by
  refine (B.term_le m).trans ?_
  have a : m.val ≤ s.B listDegree := Nat.le_of_lt_succ m.isLt
  polycost s

end SumProductProof.Second.Book

end

