import BoardWireBudget
import BoardWordAction
import BoardErrorSelection

/- The entire test needs just two bounds for marked words
and one for a full power. The two errors are charged to one
common budget. -/
set_option autoImplicit false
set_option maxHeartbeats 990000
namespace WordComparison
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open SelectedPosition MarkedWords WordDeletion ListArrays Placement
open PacketAction (act Reader)
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}
variable [NeZero m] [Finite X] [Finite D] [Finite Y]
    [Finite Q] [Finite W] [Fintype U] [Fintype V] [Finite B]
    {p e : ℕ} [Fact p.Prime] {ω c d f : ℝ}

def send (g : ℝ) (V : Type) (m : ℕ) :=
  dist A (T g)*log (↑m+1) + dist A (T g)*log (Nat.card V)
def tax (g t : ℝ) := width (pads g t)*log 2

theorem bound {F : X → Matrix V B (ZMod p)} {Δ : Reader Y B W V U (ZMod p)}
    {R C : Index X D Y Q W U → ZMod p} {I : Index X D Y Q W W → ZMod p}
    (hp : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B) (act F Δ R) c)
    (he : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B)
      (act F Δ C - tmul I (wire B (ZMod p))) c)
    (hu : Fits p ω e (pads g t) ((layout g t X D Y Q W U).pow m) (tpow R m) d)
    (hv : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) m) (word R C m) d)
    (hw : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) (m+1)) (word R C (m+1)) f)
    (hc : c+d+tax g t + width (pads g t)*log (↑m+1) ≤ f+send g V m) :
    Fits p ω e (pads g t) (finish g t X D Y Q W U B m) (tmul (ideal R I m) (wire B (ZMod p)))
      (f+send g V m+tax g t) := by
  have hx := WordAction.bound F Δ hw
  have hy := ((ErrorSelection.bound hp he hu hv).mono hc).neg
  have hz := hx.add hy Placement.nonempty (last_support.trans (show ↑(sites g t) ⊆ (pads g t : Set Plane) from larger)) (withinSet.inside _)
  rw [← matched R C I]
  suffices h : overall R C (act F Δ R) (act F Δ C) m +
      -overall R C (act F Δ R) (act F Δ C - tmul I (wire B (ZMod p))) m =
      overall R C 0 (tmul I (wire B (ZMod p))) m by rw [← h]; exact hz
  funext x
  simp only [Pi.add_apply,Pi.neg_apply,overall,Pi.sub_apply,Pi.zero_apply]
  split_ifs <;> ring

omit [NeZero m] [Fintype U] [Finite X] [Finite Y] [Finite D] [Finite W] [Finite Q] F in
lemma cast (R : Index X D Y Q W U → ℤ) (I : Index X D Y Q W W → ℤ) (m : ℕ)
    [CommRing K] :
    (Int.cast ∘ ideal R I m : Trial X D Y Q W U m → K) =
      ideal (Int.cast ∘ R) (Int.cast ∘ I) m := by
  funext x
  simp [ideal,apply_ite (Int.cast : ℤ → K)]
theorem compare [Nonempty B] {F : X → Matrix V B (ZMod p)} {Δ : Reader Y B W V U (ZMod p)}
    {R C : Index X D Y Q W U → ℤ} {I : Index X D Y Q W W → ℤ}
    (hp : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B) (act F Δ (Int.cast ∘ R)) c)
    (he : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B)
      (act F Δ (Int.cast ∘ C) - tmul (Int.cast ∘ I) (wire B (ZMod p))) c)
    (hu : Fits p ω e (pads g t) ((layout g t X D Y Q W U).pow m) (tpow (Int.cast ∘ R) m) d)
    (hv : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) m) (Int.cast ∘ word R C m) d)
    (hw : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) (m+1)) (Int.cast ∘ word R C (m+1)) f)
    (hc : c+d+tax g t + width (pads g t)*log (↑m+1) ≤ f+send g V m)
    (ht : ∀ u : ℝ, Tight charges p (temp ω e) (withinSet (pads g t))
      (record g t X D Y Q W U m) (ideal R I m) u →
      charges.real (record g t X D Y Q W U m) (ideal R I m) ≤ u + 1)
    (hw' : width (pads g t) ≤ ω)
    (hn : Nat.card (Trial X D Y Q W U m) * Nat.card B ^ 2 ≤ p^e)
    (ha : 0 ≤ f+send g V m+tax g t) :
    charges.real (record g t X D Y Q W U m) (ideal R I m) +
      dist A (T g) * log (Nat.card B) ≤ f+send g V m+tax g t+tax g t+1 := by
  rw [cast_word] at hv hw
  have h := bound hp he hu hv hw hc
  rw [← cast] at h
  exact Lift.target ready.geom ht h
    (fun _ hx => larger (SelectedPosition.support hx)) apad tpad hw' hn ha

end
end WordComparison
