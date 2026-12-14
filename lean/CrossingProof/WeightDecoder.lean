import CrossingProof.ChooseDigits
import CrossingProof.ChargeDigits

/- Chapter 8. §8.7. The simultaneous ordinary output also contains two bits of weight and the signed exponent. A selected exponent fits even on a rejected row. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

lemma wt_digits : Digits (fan s) S.rowCode.src (s.B 1300000) S.weight := by
  refine (choose_digits (x:=B.pageCode)
    (choose_digits (x:=B.markCode) (y:=B.lineCode)
      (Digits.const (k:=0) 1) (Digits.const (k:=0) 1)) S.tariff_digits).mono ?_
  unfold fee
  polycost s

lemma exp_digits : Digits (fan s) S.rowCode.src (s.B 1300000) S.exponent := by
  have u := (Easy.id (w:=fan s) (k:=0) B.markCode).snd.snd.signed_val
  refine (choose_digits (x:=B.pageCode)
    (choose_digits (x:=B.markCode) (y:=B.lineCode) u (Digits.const (k:=0) 0))
    (S.tile_digits S.u.costGate.τ)).mono ?_
  unfold fee
  polycost s

omit [s.Ample] in
lemma exp_small (r : S.Row) : (S.exponent r).natAbs ≤ 2^(fields s) := by
  refine le_trans (b:=amplitude s) ?_ (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))
  rcases r with (h|l)|t
  · exact value_room h.2.2
  · exact Nat.zero_le _
  exact S.tile_room t _

end SumProductProof.Second.Stage

end

