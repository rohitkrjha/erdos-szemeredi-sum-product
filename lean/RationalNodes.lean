import Mathlib

/- Extract one prescribed monomial by rational evaluations away from zero. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Polynomial

def node {m : ℕ} (i : Fin (m+1)) := (i.val:ℚ) + 1
lemma node_pos {m : ℕ} (i : Fin (m+1)) : 0 < node i := by unfold node; positivity

lemma extract (m d : ℕ) : ∃ b : Fin (m+1) → ℚ, ∀ n : ℕ, n ≤ m →
    ∑ i, b i * node i ^ n = if d = n then 1 else 0 := by
  let v := @node m
  let D := (Finset.univ : Finset (Fin (m+1)))
  have iv : Set.InjOn v (↑D) := by
    intro i _ j _ e
    apply Fin.ext
    exact_mod_cast add_right_cancel e
  refine ⟨fun i => (Lagrange.basis D v i).coeff d,fun n hn => ?_⟩
  have deg : (X ^ n : ℚ[X]).degree < D.card := by
    rw [degree_X_pow]
    exact_mod_cast (show n < D.card by simpa [D] using Nat.lt_succ_of_le hn)
  have e := congrArg (fun f : ℚ[X] => f.coeff d) (Lagrange.eq_interpolate iv deg)
  simpa only [Lagrange.interpolate_apply,finsetSum_coeff,eval_pow,eval_X,coeff_C_mul,coeff_mul_C,coeff_X_pow,
    mul_comm,D,v] using e.symm

lemma extract_int (m : ℕ) : ∃ b : Fin (2*m+1) → ℚ, ∀ n : ℤ, |n| ≤ m →
    ∑ i, b i * node i ^ n = if n = 0 then 1 else 0 := by
  obtain ⟨a,h⟩ := extract (2*m) m
  refine ⟨fun i => a i * node i ^ m,fun n hn => ?_⟩
  obtain ⟨lo,hi⟩ := abs_le.mp hn
  have e := h (m+n).toNat (by omega)
  have g (i : Fin (2*m+1)) : a i * node i ^ m * node i ^ n = a i * node i ^ (m+n).toNat := by
    rw [mul_assoc,← zpow_natCast,← zpow_add₀ (node_pos i).ne',← zpow_natCast,
      Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + n)]
  simp only [g,e,show m = (m+n).toNat ↔ n = 0 by omega]


end
end Ledger
