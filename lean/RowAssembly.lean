import RowSplitting

/- Chapter 7. Putting the split rows back together contracts one additional local map. -/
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

def form (m : ℕ) (D : Finset S) (σ : T → Fin d) (p : S → T → X → I)
    (f : T → X → ℝ) (a : S → I → Coef d) (t : T) :=
  ∑ x, f t x * ∏ s ∈ D, evalZ m (a s (p s t x)) (σ t).succ

omit [Fintype T] in
lemma add_form {s : S} {D : Finset S} (hs : s ∉ D) (σ : T → Fin d)
    (p : S → T → X → I) (f : T → X → ℝ) (a : S → I → Coef d) (b : I → Coef d) (t : T) :
    form m (insert s D) σ p f (Function.update a s b) t =
    ∑ i, form m D (fun u => σ u.1) (fun r u => p r u.1) (splitRow (p s) f) a (t,i) *
      evalZ m (b i) (σ t).succ := by
  simp only [form,Finset.prod_insert hs,Function.update_self,Finset.sum_mul]
  rw [Finset.sum_comm (s:=Finset.univ (α:=I))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e : ∏ r ∈ D, evalZ m (Function.update a s b r (p r t x)) (σ t).succ =
      ∏ r ∈ D, evalZ m (a r (p r t x)) (σ t).succ := by
    refine Finset.prod_congr rfl fun r hr => ?_
    rw [Function.update_of_ne (show r ≠ s by rintro rfl;contradiction)]
  rw [e]
  simp [splitRow,ite_mul]
  ring

end Ledger.Lift

end

