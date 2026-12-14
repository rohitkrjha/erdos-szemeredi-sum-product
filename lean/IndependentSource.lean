import RealTestProof
import NoCrossingBridge

/- The four-point witness supplies a plane. The real test and the six
other calibrated inequalities hold there at a minimizing price. -/
set_option autoImplicit false

theorem source_independent : Nonempty Ledger.Source :=
  Ledger.nonTree_independent.source Ledger.real_test_independent

