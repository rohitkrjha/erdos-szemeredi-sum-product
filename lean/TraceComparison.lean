import FirstComparison

/- Chapter 7. The price-supported comparison descends at one specified rate and precision. This closes the local trace hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Lift

theorem trace_transfer : TraceTransfer := by
  intro S R i r e g A C B D p d w ε h u q f hw he
  obtain ⟨τ,ht,ht',hs,hε⟩ := allowance he
  obtain ⟨E,hE,c,v⟩ := first_comparison e h q ht (p+3)
  obtain ⟨K,k⟩ := Lift.ready u hE
  obtain ⟨G,hG,b,t⟩ := k.refit (by omega : 0 < w) ht ht' (Nat.cast_nonneg (α:=ℝ) c)
  obtain ⟨j,hj⟩ := t.apply f v hG (by omega) (by omega) hs ht' ht
  exact use_affordable hj hG hs ht hε

end Ledger

end

