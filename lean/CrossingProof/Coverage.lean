import CrossingProof.Quantiles

/- Chapter 8. §8.3. Report every run containing at least a sixty-fourth of the multiset, with the last position included. Equality at the threshold is allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {M : ℕ}

variable (w : Fin M → ℕ)

lemma heavy_quantile (i x : Fin M) (pos : 0 < w x) (h : ∑ j, w j ≤ 64*w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d ≤ _ at h
  have t : below w x + w x ≤ d := by
    rw [inclusive]
    exact sum_le_sum fun j _ => by split <;> omega
  have p : 0 < d := by omega
  let k := (64*below w x)/d
  have b : k < 64 := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
  refine ⟨⟨k,b⟩,(hit_iff ..).mp ⟨fun e => (p.ne' e).elim,fun _ => ?_⟩⟩
  change 64*below w x < (k+1)*d ∧ (k+1)*d ≤ 64*(below w x+w x)
  have a : k*d ≤ 64*below w x := Nat.div_mul_le_self ..
  exact ⟨(Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self k),by rw [Nat.succ_mul];omega⟩

lemma quantile_spec (i : Fin M) (k) : Hit i k (∑ j, w j) (quantile w i k)
    (below w (quantile w i k)) (w (quantile w i k)) := (hit w i k).exists.choose_spec

lemma quantile_pos (i : Fin M) (k) (h : ∑ j, w j ≠ 0) : 0 < w (quantile w i k) := by
  have a := (quantile_spec w i k).2 h
  omega

end SumProductProof.Separator

end

