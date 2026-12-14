import CrossingProof.UpdatedCharge
import CrossingProof.UpdatedSize
import CrossingProof.TableSize

/- Chapter 8. §8.4. One step preserves the size, level, charge and description invariants, with the manuscript width multiplier. -/
set_option autoImplicit false
set_option maxHeartbeats 1720000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Correct

open CutDeck
variable {p : Params} {D : Type} {b w Z n : ℕ} {U : CutDeck b D p.rate p.K}
variable {G : CostGate D} {A : U.Catalog (Extended D)} (h : p.Correct w Z n G A)
include h

lemma well (hw : 12*p.K ≤ w) (hz : p.buffer w ≤ Z) :
    Well A.output.full p.K (2^20*w) ((p.K+2)*Z) (12*n) where
  size c := by simpa using h.size (A.output.proj.cfg c)
  heat r := (h.alt r.1.1.1 r.1.1.2).heat r.1.2
  charge r f := by
    change |A.output.charge ⟨r.1.1,r.1.2⟩ f| ≤ _
    rcases A.charge_cases r.1.1 r.1.2 with e|e
    · rw [e]; push_cast; exact h.charge_bound hz _ _ _
    rw [e,Pi.zero_apply,abs_zero]
    positivity
  records := h.records hw

end SumProductProof.Grammar.Params.Correct

end

