import RoundedEntry

/- Chapter 7. Select each local value once for all occurrences of that value in a family of linear forms. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {d : ℕ}
variable {m l : ℕ} {B δ : ℝ} {T I X : Type} [Fintype T]

lemma Errors.family (h : Errors d l m B δ) (u : I → ℝ) (σ : T → Fin d)
    (f : T → I → ℝ) (K : Finset I) :
    ∃ a : I → Coef d, (∀ i, Good m l B δ (u i) (a i)) ∧
      ∑ t, (∑ i ∈ K, f t i * evalZ m (a i) (σ t).succ)^2 ≤
        exp (δ*l)^2 * ∑ t, ∑ i ∈ K, (f t i)^2 := by
  induction K using Finset.induction_on with
  | empty =>
    choose a ha using fun i => h.entry (u i)
    exact ⟨a,ha,by simp⟩
  | @insert j K hj ih =>
    obtain ⟨a,ha,e⟩ := ih
    let g (t : T) := ∑ i ∈ K, f t i * evalZ m (a i) (σ t).succ
    obtain ⟨b,hb,q⟩ := h.row (u j) σ (fun t => f t j) g
    let A := Function.update a j b
    have t : A j = b := Function.update_self ..
    refine ⟨A, fun i => ?_,?_⟩
    · by_cases h : i = j
      · rw [h,t]; exact hb
      rw [show A i = a i from Function.update_of_ne h ..]
      exact ha _
    have k (v : T) : ∑ i ∈ K, f v i * evalZ m (A i) (σ v).succ = g v := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [show A i = a i from Function.update_of_ne (show i ≠ j by rintro rfl; contradiction) ..]
    simp only [Finset.sum_insert hj,t,k,Finset.sum_add_distrib,mul_add]
    exact q.trans (add_le_add le_rfl e)

end Ledger.Lift

end

