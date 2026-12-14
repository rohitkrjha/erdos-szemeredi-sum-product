import ForcedGrid

/- Chapter 7. Failure of the real estimate gives an even integral split. The separating menu would have a strictly higher price, contradicting the comparison in all contexts. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Smooth

theorem TraceTransfer.test (h : TraceTransfer) : RealTest := by
  intro d p hp
  by_contra bad
  obtain ⟨T,⟨f⟩⟩ := failed_test bad
  obtain ⟨l,hl⟩ := layout d hp T f.probes
  obtain ⟨A,hA⟩ := exists_nat_gt (l.Rate / l.margin)
  obtain ⟨b⟩ := l.choose_gate f.large A
  exact b.separate.not_ge (p.order
    (Layout.forcing h hp hl ((div_lt_iff₀ l.margin_pos).mp hA).le b))

end Ledger

end

