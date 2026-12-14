import CombineDictionaries
import KernelCounting
import MapAction

/- Chapter 7. Expand a real kernel first, then record the restrictions by its integral summands. Clearing or restoring the common scalar changes none of the prices. -/
set_option autoImplicit false
set_option maxHeartbeats 1780000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

variable [Fintype X] [Finite Y] {u : X × Y → ℝ} {f : X → ℤ}

lemma Below.expand (h : Below g C n z P f) (hn : 0 < n) (e : Kernels (P.prod (Q.map i)) u k)
    (hk : (k:ℝ) ≤ exp r) (c : ℝ) :
    ∃ H, Rated H C (tax g) ∧ ∃ b, Span H n z Q (fun y => c * act f u y) b r := by
  obtain ⟨I,F,a,v,hi,ha,hv⟩ := e
  let L (j : I) (y : Y) := ∑ x, f x * v j (x,y)
  have t (j : I) : P.Res f (Q.map i) (L j) :=
    (Board.res_iff ..).mpr ⟨v j,ha j,fun _ => rfl⟩
  choose H he hj using fun j => h.record (t j) hn
  obtain ⟨D,hD,hd⟩ := assemble H he
  obtain ⟨b,hb⟩ := exp_bound (fun j => c*a j)
  refine ⟨D,hD,b,I,F,fun j => c*a j,L,(Nat.cast_le.mpr hi).trans hk,hb,
    fun j => (hj j).mono (hd j),fun y => ?_⟩
  simp only [act,hv,L,Finset.mul_sum,Int.cast_sum,Int.cast_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

end Ledger.Lift

end

