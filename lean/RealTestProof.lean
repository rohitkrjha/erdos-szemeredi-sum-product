import TraceComparison
import RealReduction

/- Chapter 7. The trace comparison eliminates every failed approximation test at a minimal price. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

theorem real_test_independent :
    ∀ (d : Stage) (p : Tariff d.E), Least p → Tested p.book :=
  trace_transfer.test

end Ledger

end

