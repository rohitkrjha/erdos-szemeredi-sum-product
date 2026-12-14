import CrossingProof.BoundedRows
import CrossingProof.RealWidth

/- Chapter 8. §8.5. Translate every scale index used at the host boundary into an ordinary power of ℓ. The two output digits of an ordinary host can be generated simultaneously with polynomial cost. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable (s : Scale)

lemma Scale.host_powers :
    s.n = s.L ^ (10^10) ∧
    Soup.fields s = s.L ^ 100 ∧
    Soup.gates s = s.L ^ 1000 ∧
    Soup.fan s ^ 4 = s.L ∧
    s.B (peak - 10000 * 10000) = s.L ^ (10^10-10000) := by
  refine ⟨(s.L_pow (10^10)).symm,(s.L_pow 100).symm,(s.L_pow 1000).symm,?_,(s.L_pow (10^10-10000)).symm⟩
  exact (s.B_mul 2500 4).symm

lemma Scale.host_fan (k : ℕ) : s.L ≤ k^4 ↔ Soup.fan s ≤ k := by
  have e : Soup.fan s ^ 4 = s.L := s.host_powers.2.2.2.1
  rw [← e]
  exact ⟨fun h => le_of_not_gt fun r => not_lt.mpr h (Nat.pow_lt_pow_left r (by decide)),
    fun h => Nat.pow_le_pow_left h _⟩

lemma Host.Fast.joint {s : Scale} {F : Host s} (h : F.Fast) :
    Low 0 s.invocCodec.src (s.L^(10^26+1)) 2 F.run := by
  refine (h.digits.low 2).mono ?_
  rw [s.L_pow]
  exact Scale.Bpay (Scale.Bprod s.two_B le_rfl) (by decide : 1+10^30 ≤ 10000*(10^26+1))

lemma Host.Fast.three {s : Scale} {F : Host s} (h : F.Fast) (u : s.Invoc) :
    F.run u = -1 ∨ F.run u = 0 ∨ F.run u = 1 := by
  have g : |F.run u| ≤ 1 := h.bound _ _ _ _
  rw [abs_le] at g
  omega

end SumProductProof

end

