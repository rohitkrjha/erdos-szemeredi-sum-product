import CoefficientRounding
import VisibleIndices

/- A bounded coefficient multiplying any output network yields a legitimate summand. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

lemma reading {f : Duo w → ℤ} {d : ℕ} {s : ℝ} (a : Has (ports w) f w c)
    (h : ∀ x, |(f x:ℝ)| ≤ box d) (hs : |s| ≤ box b) (hn : m+c+d+b+1 ≤ n) :
    ∃ t : Term w, t.small (n+n+c) ∧ ∀ x : Duo w, Close m (s*(f x:ℝ)) (t.read x) := by
  obtain ⟨u,v,k,l,p,q,A,B,C,D,h₁,h₂,h₃,h₄,a₁,a₂,a₃,a₄,four⟩ := a
  obtain ⟨z,g,r⟩ := cleared_coefficient hs p q hn
  refine ⟨make k A B C D z n,make_bound k a₁ a₂ a₃ a₄ g,fun x => ?_⟩
  rw [Term.read,make_value k h₁ h₂ h₃ h₄,← four,Int.cast_mul,Int.cast_mul,Int.cast_natCast]
  exact r _ (h x)

lemma rate (d : ℕ) (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ w : ℕ in atTop, exp (ε*w) ≤ box (w/d) := by
  have d' : (0:ℝ) < d := by exact_mod_cast hd
  have l := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨log 2/(2*d),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*d)] with w h
  rw [← Dyad.expo,Real.exp_le_exp,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have j : w ≤ w/d*d + d := by
    have := Nat.mod_add_div w d
    have := Nat.mod_lt w hd
    rw [Nat.mul_comm (w/d) d]
    omega
  have k : (w:ℝ) ≤ 2*((w/d:ℕ):ℝ)*d := by
    exact_mod_cast (show w ≤ 2*(w/d)*d by rw [Nat.mul_assoc]; omega)
  linarith only [mul_le_mul_of_nonneg_left k l.le]


end
end Ledger.Square
