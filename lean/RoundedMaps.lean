import RowAssembly

/- Chapter 7. Select all local maps by induction. The mixed terms at each new site have nonpositive sum, so the squared norm grows by at most the square of the coordinate bound. -/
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

theorem Errors.maps (h : Errors d l m B δ) (u : S → I → ℝ) (D : Finset S)
    (σ : T → Fin d) (p : S → T → X → I) (f : T → X → ℝ) (hf : Separates D p f) :
    ∃ a : S → I → Coef d, (∀ s i, Good m l B δ (u s i) (a s i)) ∧
      ∑ t, (form m D σ p f a t)^2 ≤
        (exp (δ*l)^2)^D.card * ∑ t, ∑ x, (f t x)^2 := by
  induction D using Finset.induction_on generalizing T with
  | empty =>
    choose a ha using fun s i => h.entry (u s i)
    refine ⟨a,ha,?_⟩
    simp [form,hf.empty]
  | @insert s D hs ih =>
    obtain ⟨a,ha,e⟩ := ih (fun t : T × I => σ t.1) _ _ hf.split
    let g := form m D (fun v : T × I => σ v.1) (fun r v => p r v.1)
      (splitRow (p s) f) a
    obtain ⟨b,hb,q⟩ := h.family (u s) σ (fun t i => g (t,i)) Finset.univ
    refine ⟨Function.update a s b,fun r i => ?_,?_⟩
    · by_cases hr : r = s
      · rw [hr,Function.update_self]; exact hb _
      rw [Function.update_of_ne hr]; exact ha _ _
    simp only [add_form hs, Finset.card_insert_of_notMem hs,pow_succ' _ D.card,mul_assoc]
    refine q.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [splits_energy,Fintype.sum_prod_type] at e
    exact e

end Ledger.Lift

end

