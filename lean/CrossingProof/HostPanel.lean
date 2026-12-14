import CrossingProof.CircuitPanel
import CrossingProof.OrderedPins

/- Chapter 8. §8.6. The host circuit is one constant-width panel. Its size bound is fixed before choosing the scale and the host. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

abbrev z₁ := peak + 20000
abbrev p₁ : ℕ := 10^32
abbrev k₁ : ℕ := 10^31

variable {s : Scale}
lemma port_pos (s : Scale) : 0 < s.ports :=
  (Nat.mul_pos s.L_pos (s.B_pos peak)).trans_le (Nat.le_add_left ..)

lemma port_bound (s : Scale) [s.Ample] : s.ports ≤ s.B z₁ := by
  have h : s.headLen ≤ s.B 10006 := s.header_len.trans (by pay_bound s)
  apply Scale.Bpay (Scale.Bsum h (Scale.Bprod (s:=s) (i:=10000) (j:=peak) le_rfl le_rfl))
  decide

def Handles (A : Slab s.ports) (F : Host s) := ∀ u, A.value (s.around u) = F.run u

lemma panel_of_host [s.Ample] {F : Host s} (h : F.Fast) :
    ∃ A : Slab s.ports, A.Small (s.B p₁) (s.B 100) ∧ Handles A F := by
  have e := (port_bound s).trans (s.B_mono (show z₁ ≤ k₁ by decide))
  obtain ⟨A,small,val⟩ := circuit_panel (s.fast_invocCodec (w:=0)) (s.around_easy (k:=0))
    h.digits (fun a => h.bound ..) (by rw [mul_zero,zero_add]; pay_bound s) e
  refine ⟨A,small.mono (by pay_bound s) (s.base_size (by decide) |>.trans (s.B_mono (by decide))),?_⟩
  intro u
  rw [val,finsum_eq_sum_of_fintype]
  simp [s.around_inj.eq_iff]

end SumProductProof.First

end

