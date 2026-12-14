import ExtraSupply

/- Chapter 7. Choose the number of repetitions so that one extra copy costs less than half the allowed rate. The choice is independent of the mesh size. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {g : Stretch i}
    {A B : Menu R} {C D : Menu S} {a b : ℝ} {n m : ℕ}

open Dyad

lemma extra_cost (L U V : Menu S) {δ : ℝ} (h : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, Pieces (contextPower L U V (n*k) * L^n)
      ((alt (L*U) V)^(n*k)) (exp (δ*↑(n*k))) := by
  obtain ⟨r,e⟩ := Pieces.coordinates L 1
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (log 2*r/δ))
  have key := (div_lt_iff₀ h).mp ((le_max_right ..).trans_lt hk)
  refine ⟨k,by exact_mod_cast ((le_max_left ..).trans_lt hk),fun j => ?_⟩
  have a : Pieces (contextPower L U V (j*k)) ((alt (L*U) V)^(j*k)) 1 := by
    simpa only [send_id,contextPower] using (Pieces.id (L^(j*k))).context le_rfl id U V
  have b := a.mul (e.power j)
  rw [one_pow,mul_one,one_mul,← Dyad.mul,← Dyad.expo] at b
  refine b.bigger (Real.exp_le_exp.mpr ?_)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left key.le (Nat.cast_nonneg j)]

end Ledger

end

