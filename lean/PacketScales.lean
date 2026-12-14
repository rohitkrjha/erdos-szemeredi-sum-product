import PacketAssembly

/- List alphabet sizes and the starting scale for the routing construction. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace PacketScales
noncomputable section
open Classical PacketParameters PacketAssembly MatrixRoutes DyadicPlan
open HubRoutes (lowFee roundFee Alphabet)
open Real (log exp)

lemma box (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    log (Fintype.card (Alphabet ι r)) ≤ (sizeFactor ι:ℝ)*r := by
  rw [mask_count]
  push_cast
  rw [Real.log_pow,Nat.cast_mul]
  exact mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

def need (ι b : Type) [Fintype ι] [DecidableEq ι] [Fintype b] (C : ℕ) :=
  Fintype.card (Option b) + size ι + loss ι C + SubsetBounds.loss ι + price ι (size ι) + 1

end
end PacketScales
