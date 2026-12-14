import BoardSymbolVolume
import BoardErrorCost

/- Move the two rank estimates through the same rectangle and
insert the selected family of probes. The price holds for both
the ordinary and the exceptional error. -/
set_option autoImplicit false
set_option maxHeartbeats 1070000
namespace DiscrepancyBound
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement PacketCosts ProbeLists
open ArrayBudget HybridWords DecodedAction CornerBound
open ErrorCost (budget)
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)
variable {ω : ℝ} {e : ℕ}

include s in
lemma box_bound (ht : 2*t ≤ ω) (hn : Nat.card (PacketVolume.Rect d w) ≤ p^e) :
    Fits p ω e (pads g t) (corners t (Fin n) (Fin N) (Fin d.d) w.B w.V) (pack (errors w))
      (work (Fin n) (Fin d.d × w.B) - n*ArrayBudget.gain β r +
        t*(vertical M₀ n r N g + log 2)) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  have hg : 0 < g := zero_lt_one.trans_le s.far
  have hi : log (Fintype.card (Fin N)) ≤ β * Fintype.card (Fin n) * (g*ArrayBudget.rate r-ArrayBudget.rate r)/2 := by
    simpa only [Fintype.card_fin] using s.room
  have hc := PacketCosts.across w (rate_pos r) (mul_nonneg hg.le (rate_pos r))
    s.first s.last hi
  have hd := PacketCosts.up w
  rw [Fintype.card_fin] at hc
  simp only [Fintype.card_fin] at hd
  exact both s.nonneg ht hn hc (hd.mono (SymbolVolume.column d s)) (SymbolVolume.up_pos s)

include s in
lemma one (ht : 2*t ≤ ω) (hn : Nat.card (PacketVolume.Rect d w) ≤ p^e)
    (Δ : Decoder d w) (S : Tag N b → Matrix d.U d.W ℤ) :
    Fits p ω e (pads g t) ((idealDisp d g t).prod (Board.wire A (T g) (DecodedAction.Small d w)))
      (error d w Δ S) (budget d w g t) := by
  have hb := box_bound d w s ht hn
  exact (ResidualTransfer.bound (left d) (right d) Prod.fst (E:=GoodTerms.remainder w)
    (fun q => (S q).map Int.cast) Δ hb).mono (ErrorCost.bound d w s.far t)

end
end DiscrepancyBound
