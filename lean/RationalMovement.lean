import ManyMovements
import ExceptionalPrimes
import RationalValues

/- The archimedean comparison inherits midpoint convexity by testing
the same integral tensor at every prime. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [Finite X]
    {H : Book S} {L R M : Board S X} {D : Finset S} {n : ℕ}

lemma Tested.mid (ht : Tested H) (hg : Geometric H) (w : Walk D n L R M) (x : X → ℤ) :
    H.real M x ≤ (H.real L x+H.real R x)/2 := by
  by_cases hx : x = 0
  · simp [Book.real,hx]
  by_contra! err
  let a := (H.real L x+H.real R x)/2
  have he : 0 < H.real M x - a := sub_pos.mpr err
  have ha := ht.exceptions (B:=M) hg (show (0:ℝ) < 1 from one_pos) hx (withinSet.inside D) he
  obtain ⟨N,hN⟩ := ha.bddAbove
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (N+1)
  have h := hg.midway p 1 D n w (Tight.initial (H.val_le_real L x))
    (Tight.initial (H.val_le_real R x))
  have hi : p ≤ N := hN ⟨hq,h.mono (show a ≤ H.real M x-(H.real M x-a) by linarith)⟩
  omega

lemma Tested.qmid (ht : Tested H) (hg : Geometric H) (w : Walk D n L R M) (x : X → ℚ) :
    H.qreal M x ≤ (H.qreal L x+H.qreal R x)/2 := ht.mid hg w (cleared x)


end
end Ledger
