import CrossingProof.EntryBounds

/- Chapter 8. §8.6. One table lookup for each desired record digit. A comparison distinguishes the root at address zero, the only record where the signed pin is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)
variable {σ : Type} {D : Signals σ} {r : σ → B.Row}
variable (h : Narrow B) (v : B.code.Easy (ar s) D 0 r)
include h v

lemma digit_record (p : B.L.R → ℤ) : Digits (ar s) D 1 (fun t => p (r t).2) := by
  intro j
  have a := v.snd.tableBit ((B.short h).trans (s.B_mono (show 200 ≤ 400 by decide)))
    (fun x => (p x).testBit j)
  rw [Nat.mul_zero,Nat.zero_add] at a
  exact a

variable [s.Ample]
lemma anchor_test : Test (ar s) D (s.B 10010) (fun t => B.anchor (r t)) := by
  refine ((B.table h (r:=r) v.snd B.first).and (v.fst.fst.eq_const s.zeroID)).mono ?_
  rw [s.pid_len]
  polycost s

omit h in
lemma negative_pin :
    Digits (ar s) D (s.B 10100) (fun t => -((r t).1.2.2.val : ℤ)) := by
  have b (t) : ((0:ℤ) - (r t).1.2.2.val).natAbs ≤ 2^(s.B 10020) := by
    refine le_trans ?_ (room_for_entries s)
    have z := (r t).1.2.2.isLt
    omega
  have u := (Digits.const (k:=0) 0).sub v.fst.snd.snd.fin_val.cast _ b
  simp only [zero_sub] at u
  exact u.mono (by polycost s)

lemma power_bits : Digits (ar s) D (s.B 40000) (fun t => B.power (r t)) := by
  have z := Digits.ite (B.anchor_test h v) (B.negative_pin v) (.const (k:=0) 0)
  refine ((B.digit_record h v (fun u => B.L.charge u B.C.τ)).add z _
    (fun t => B.power_abs h (r t))).mono ?_
  polycost s

end SumProductProof.First.Library

end

