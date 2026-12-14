import CoordinateBudget
import OnePrecision

/- Chapter 7. The local form of the trace comparison. A grid of width w suffices for one prescribed accuracy and one input alphabet. The size bound concerns that input alphabet only. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

/-- A fixed precision, rate and visible dictionary of requested outputs. -/
def TraceTransfer : Prop :=
  ∀ {S R : Type} {i : S → R} {r : R → S} (_ : Function.LeftInverse r i)
    (g : Stretch i) {A C : Menu S} {B : Menu R}
    {D : Finset (ℕ × Tile S)} {p d w : ℕ} {ε : ℝ},
    Sim (Menu.send i A) B → Backed g B C (-32 * w) w →
      Valid D A → FitsWord D d → 32 * (p+d+1) ≤ w →
      0 < ε → Prepared D C ε p

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {r : R → S} {A C L Y : Menu S} {B : Menu R}
  {D : Finset (ℕ × Tile S)} {p d w m : ℕ} {ε : ℝ}

lemma TraceTransfer.batch (h : TraceTransfer) (g : Stretch i) (hr : Function.LeftInverse r i)
    (hd : Valid D A) (hf : FitsWord D d)
    (hA : Raises A C m) (j : Sim (send i C) B)
    (k : Backed g B L (-32 * w) w)
    (t : Pieces L (Y^m) (exp (ε/2*m))) (hm : 0 < m) (he : 0 < ε)
    (hw : 32*(p+d+2)*m ≤ w) :
    Batches D Y ε p := by
  have e : 32 * (p*m+1+d*m+1) ≤ w := by
    simp only [Nat.mul_assoc, Nat.add_mul] at hw
    omega
  exact (h hr g j k (hd.raised hA) (hf.raise m) e (by positivity : 0 < ε/2*m)).finish hm t

end Ledger

end

