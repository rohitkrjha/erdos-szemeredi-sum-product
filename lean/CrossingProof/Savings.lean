import CrossingProof.KeyMass
import CrossingProof.StampedRows
import CrossingProof.ScaleLogs

/- Chapter 8. §8.6. Exact scale arithmetic with P=10^10 and G=10^6. The cap allows three extra powers and the separator shrinks by G+10, leaving room for the fixed tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

abbrev leftOver := peak - gap - 60000

variable (s : Scale) [s.Ample] {X d : ℕ}

omit [s.Ample] in
lemma crossing_count (le : s.B shrinkBy * X ≤ capacity s + s.B maxPart*(s.N*s.L)) :
    X ≤ s.N * s.B leftOver := by
  apply (Nat.mul_le_mul_left_iff (s.B_pos shrinkBy)).mp
  refine le.trans ?_
  rw [capacity,mul_left_comm (s.B maxPart) s.N,← mul_add,mul_left_comm (s.B shrinkBy) s.N]
  refine Nat.mul_le_mul_left _ ?_
  rw [← s.B_add shrinkBy leftOver]
  exact (Scale.Bsum (s:=s) (i:=peak+30000) le_rfl (Scale.Bprod (s:=s) (i:=maxPart) (j:=10000) le_rfl le_rfl)).trans
    (s.B_mono (by decide : max (peak+30000) (maxPart+10000)+1 ≤ shrinkBy+leftOver))

lemma leftovers (cx : X ≤ s.N*s.B leftOver) (hd : d ≤ s.B 1) :
    (X+1)*(1+d) + (s.N*2+X*2) ≤ s.N*s.B (peak-gap) := by
  have u : X+1 ≤ s.N*(s.B leftOver+1) := by
    rw [mul_add,mul_one]
    exact Nat.add_le_add cx s.N_pos
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ u)
    (Nat.add_le_add le_rfl (Nat.mul_le_mul_right 2 cx))).trans ?_
  rw [mul_assoc,mul_assoc,← mul_add,← mul_add]
  apply Nat.mul_le_mul_left
  polycost s

end SumProductProof.First

end

