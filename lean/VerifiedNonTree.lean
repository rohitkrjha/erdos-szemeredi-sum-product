import NormalizedFour

/- Discharge NoCrossing with the checked diagonal construction. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

theorem four_independent :
    ∃ p : Tariff (Fin 4), p (Menu.base (Fin 4)) = 1 ∧
    max (p.gap 0 1 + p.gap 2 3) (p.gap 0 3 + p.gap 2 1) < p.gap 0 2 + p.gap 1 3 :=
  noCrossing_implies_four SumProductProof.no_crossing

end
end Ledger
