import CrossingProof.SecondCompression
import CrossingProof.UniversalHost

/- Chapter 8. §8.7. Both uniform approximations apply at a common scale. Their combined error is at most one half modulo even integers, but the diagonal input has difference exactly one. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Classical
namespace SumProductProof

open Filter

theorem no_crossing : ¬ CrossingRule := by
  intro cross
  have together := universal_host.and ((first_formatted cross).and (second_compression cross))
  obtain ⟨_,s,_,⟨F,fast,diagonal⟩,first,second⟩ := (Scale.by_nat together).exists
  obtain ⟨B,one⟩ := first F fast
  obtain ⟨A,small,bounded,two⟩ := second B
  obtain ⟨x,eq⟩ := diagonal A small bounded
  have absurd := ((one x).trans (two x)).diag eq
  norm_num at absurd

end SumProductProof

end

