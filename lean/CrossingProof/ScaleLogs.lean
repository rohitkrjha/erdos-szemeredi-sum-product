import CrossingProof.CostProof

/- Chapter 8. §8.5. An index into any of the local arrays has length at most B(2). This separates the address size of the array from its cardinality. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

syntax "polycost " term:max : tactic
macro_rules
  | `(tactic| polycost $s:term) => `(tactic|
    (apply SumProductProof.Scale.Bpay (s:=$s)
     · repeat' first
         | assumption
         | exact le_rfl
         | exact (SumProductProof.Scale.T_lt $s).le
         | with_reducible apply SumProductProof.Scale.Bprod
         | with_reducible apply SumProductProof.Scale.Bsum
         | with_reducible apply SumProductProof.Scale.Bpow
         | exact SumProductProof.Scale.base_size $s (by decide)
     · decide))

namespace Scale
variable {s : Scale} [s.Ample]

lemma local_log {a n : ℕ} (h : n ≤ s.B a) (small : a ≤ 10^100) :
    Nat.clog 2 n ≤ s.B 2 := by
  have u : Nat.clog 2 n ≤ a*s.T := by
    rw [Nat.clog_le_iff_le_pow (by decide),← s.B_eq]
    exact h
  exact u.trans (Bprod (s.base_size small) s.T_lt.le)

set_option exponentiation.threshold 6500 in
lemma local_bound {a : ℕ} (small : a ≤ 10^100) : s.B a ≤ s.N :=
  (s.B_le_N (small.trans ((show 10^100 ≤ horizon from
    Nat.pow_le_pow_right (by decide) (by decide : 100 ≤ 6000)).trans Ample.far))).le

lemma local_small (s : Scale) [s.Ample] {a : ℕ} (small : a ≤ 10^100) :
    a*s.T ≤ s.B 2 := Bprod (s.base_size small) s.T_lt.le

lemma whole_poly {v : ℕ} (h : v ≤ s.B peak) :
    v * (s.L+1)^2 * 1000 + 3 + s.B 1 ≤ s.B (peak+20005) := by
  polycost s
end Scale

end SumProductProof

end

