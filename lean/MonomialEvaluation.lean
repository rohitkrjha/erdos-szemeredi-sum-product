import PriceHomogeneity

/- Substitution on tensor powers and evaluation of monomial families. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S X I J : Type} {U V : Pack S} {n m : ℕ}

lemma Pack.power_rat (U : Pack S) (n : ℕ) :
    (Pack.block U.B U.live n).rat = tpow U.rat n := by
  funext x
  change Fin n → U.X at x
  change ((tpow U.x n x : ℤ) : ℚ) = tpow U.rat n x
  simp [tpow_apply,Pack.rat]

lemma power_built {P : Board S X} {f : X → ℚ} (h : U.B.Res U.rat P f) (n : ℕ) :
    Built ((just (Tile.make U))^n) (P.pow n) (tpow f n) := by
  refine ⟨Pack.block U.B U.live n,?_,?_⟩
  · rw [← map_pow,Tile.block]
    exact Finset.mem_singleton_self _
  rw [U.power_rat]
  exact h.pow n

lemma monomial_product (a : X → ℚ) (w : X → ℕ) (r : ℚ) (x : Fin n → X) :
    tpow (fun y => a y * r ^ w y) n x = (∏ i, a (x i))*r ^ (∑ i, w (x i)) := by
  simp only [tpow_apply,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

lemma initial_product (a : X → ℚ) (w : X → ℕ) (x : Fin n → X) :
    tpow (fun y => a y * if w y = 0 then 1 else 0) n x =
      (∏ i, a (x i))*(if 0 = ∑ i, w (x i) then 1 else 0) := by
  have g (y : X) : (if w y = 0 then 1 else 0 : ℚ) = 0 ^ w y := by
    by_cases h : w y = 0
    · simp [h]
    simp [h,zero_pow h]
  simp only [g,monomial_product]
  by_cases h : ∑ i, w (x i) = 0
  · simp [h]
  simp [Ne.symm h,zero_pow h]


end
end Ledger
