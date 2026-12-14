import CrossingProof.TableSizes

/- Chapter 8. §8.7. Test validity of the three row types and bound the total length of a field name. The row validity test also bounds the input length. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns

variable [s.Ample]

lemma page_fast (B : Book s) : B.pageCode.Fast (smallArity s) (s.B 700000) := by
  refine (((B.key.prod (fast_fin _)).prod ((fast_fin _).prod (fast_signed _))).sum
    ((B.key.prod (fast_tiny _)).prod B.fast_block)).mono ?_
  have a := count_len s
  have b := small_log s
  have c := pos_bits s
  rw [len_tiny] at c
  unfold width
  polycost s

lemma row_fast : S.rowCode.Fast (fan s) (fields s) := by
  refine (((page_fast B).sum (B.key.prod (fast_tiny _))).widen
    (s.B_mono (by decide : 400 ≤ 2500))).mono ?_
  have a := S.cell_bits
  rw [len_tiny] at a
  polycost s

lemma coord_len : S.coordCode.len ≤ fields s := by
  have a := B.fmt.key_len
  have b := B.fmt.coord_len
  unfold shortWidth at a b
  have c := S.dye_bits
  have d := pin_bits B
  have e := pos_bits s
  have f := small_log s
  have g : (tiny S.u.D).len ≤ s.B 2 := by
    rw [len_tiny]
    exact Scale.local_log S.u.dim (by decide)
  have h : (tiny Unit).len = 0 := by simp
  simp only [coordCode,insideCode,oldCode,placeCode,stampCode,sockCode,msgCode,colorCode,
    Codec.len_sum,len_prod,len_bool,len_fin,h]
  polycost s

end SumProductProof.Second.Stage

end

