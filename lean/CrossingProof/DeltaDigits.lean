import CrossingProof.EntryDigits

/- Chapter 8. §8.6. Compute the local contribution to each of the additive tests. Both correction terms are switched by the same root condition. -/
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

variable [s.Ample]
lemma adjust_bits (d : B.D) :
    Digits (ar s) D (s.B 40000) (fun t => B.adjust (r t).1.2.2 d) := by
  have z := (Digits.const (k:=0) (B.C.slope d)).mul (B.negative_pin v) (s.B 10020)
    (fun t => (B.scaled_abs h (r t).1.2.2 d).trans (by
      apply le_trans _ (room_for_entries s)
      omega))
  refine (z.sub (.const (k:=0) (B.C.limit d)) (s.B 10020) (fun t =>
    (B.adjust_abs h (r t).1.2.2 d).trans (le_trans (by omega) (room_for_entries s)))).mono ?_
  polycost s

lemma delta_bits (d : B.D) :
    Digits (ar s) D (s.B 60000) (fun t => B.delta (r t) d) := by
  have z := Digits.ite (B.anchor_test h v) (B.adjust_bits h v d) (.const (k:=0) 0)
  have eq (t) : B.L.charge (r t).2 d +
      (if B.anchor (r t) then B.adjust (r t).1.2.2 d else 0) = B.delta (r t) d := by
    rw [delta,Pi.add_apply]
    split <;> rfl
  exact (((B.digit_record h v (fun u => B.L.charge u d)).add z (s.B 10020)
    (by intro t; rw [eq]; exact B.delta_abs h _ d)).congr eq).mono (by polycost s)

end SumProductProof.First.Library

end

