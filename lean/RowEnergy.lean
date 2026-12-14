import RoundedMaps
import IntegralSize

/- Chapter 7. Normalize each integer row by its own exponential norm bound. All secondary coordinates then obey the same entrywise estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {m l : ℕ} {B δ : ℝ} {T I X : Type} [Fintype T]
variable {S : Type} [Fintype X] [Fintype I]

def normed (f : T → X → ℤ) (r : T → ℝ) (t : T) (x : X) := (f t x:ℝ) / exp (r t)

omit [Fintype I] in
lemma energy {f : T → X → ℤ} {r : T → ℝ} (h : ∀ t, Arch (f t) (r t)) :
    ∑ t, ∑ x, (normed f r t x)^2 ≤ (Fintype.card T:ℝ) := by
  have k (t : T) : ∑ x, (normed f r t x)^2 ≤ 1 := by
    simp only [normed,div_pow,← Finset.sum_div,← weight_eq]
    rw [div_le_iff₀ (by positivity),one_mul,← Real.exp_nat_mul]
    norm_num
    exact h t
  exact (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => k t).trans (by simp)

omit [Fintype T] [Fintype I] in
lemma rescale {f : X → ℤ} {g : X → ℝ} {r a : ℝ}
    (h : |∑ x, ((f x:ℝ) / exp r) * g x| ≤ a) :
    |∑ x, (f x:ℝ) * g x| ≤ a * exp r := by
  simp only [div_mul_eq_mul_div,← Finset.sum_div,abs_div,abs_of_pos (Real.exp_pos _)] at h
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

lemma Errors.rows (h : Errors d l m B δ) (u : S → I → ℝ) (D : Finset S)
    (σ : T → Fin d) (p : S → T → X → I) (f : T → X → ℤ) (r : T → ℝ)
    (hf : ∀ t, Arch (f t) (r t)) (hs : Separates D p (normed f r)) :
    ∃ a : S → I → Coef d, (∀ s i, Good m l B δ (u s i) (a s i)) ∧
      ∀ t, |∑ x, (f t x:ℝ) * ∏ s ∈ D, evalZ m (a s (p s t x)) (σ t).succ| ≤
        exp (δ*l)^D.card * (Fintype.card T:ℝ) * exp (r t) := by
  obtain ⟨a,ha,e⟩ := h.maps u D σ p _ hs
  refine ⟨a,ha,fun t => rescale ?_⟩
  have c : (1:ℝ) ≤ Fintype.card T := by
    exact_mod_cast Nat.succ_le_iff.mpr (Fintype.card_pos_iff.mpr ⟨t⟩)
  have q : (Fintype.card T:ℝ) ≤ (Fintype.card T:ℝ)^2 := by nlinarith
  rw [← abs_of_nonneg (by positivity : 0 ≤ exp (δ*l)^D.card * (Fintype.card T:ℝ)),← sq_le_sq]
  rw [mul_pow,← pow_mul,mul_comm D.card,pow_mul]
  exact (Finset.single_le_sum (f:=fun t => form m D σ p (normed f r) a t ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ t)).trans
      (e.trans (mul_le_mul_of_nonneg_left ((energy hf).trans q) (by positivity)))

end Ledger.Lift

end

