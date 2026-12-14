import CrossingProof.HostBudget

/- Chapter 8. §8.5. Compositional size proof with automatic instantiation of the exponents of intermediate products. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

set_option exponentiation.threshold 6500 in
lemma Scale.base_size (s : Scale) [s.Ample] {n : ℕ} (h : n ≤ 10^100) : n ≤ s.B 1 :=
  s.tiny (h.trans (Nat.pow_le_pow_right (by decide) (by decide : 100 ≤ 6000)))

syntax "pay_bound " term:max : tactic
macro_rules
  | `(tactic| pay_bound $s:term) => `(tactic|
    (apply SumProductProof.Scale.Bpay (s:=$s)
     · repeat' first
         | assumption
         | exact le_rfl
         | apply SumProductProof.Scale.Bsum
         | apply SumProductProof.Scale.Bprod
         | apply SumProductProof.Scale.Bpow
         | exact (SumProductProof.Scale.T_lt $s).le
         | exact SumProductProof.Scale.base_size $s (by decide)
     · decide))

example (s : Scale) [s.Ample] {x : ℕ} (h : x ≤ s.B 24) : x * (s.L + 1) + 2 ≤ s.B 10029 := by
  pay_bound s

end SumProductProof

end

