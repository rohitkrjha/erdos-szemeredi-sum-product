import CrossingProof.TileRuns
import CrossingProof.SignedTotals

/- Chapter 8. §8.6. The valid encodings appear once each. At a fixed exterior word the weight product reduces to the single corner entry. -/
set_option autoImplicit false
set_option maxHeartbeats 1610000
noncomputable section
open Classical
namespace SumProductProof.First.Display

open CircuitBook
variable {α : Type} {n m q b : ℕ} {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (d : Display c lab wt (m+1) q) (r : Fin (n+1) ≃ Link c.idx (m+1))

lemma output_test (h : b ≤ m+1) (x : Fin b → Bool) (a : α) :
    (∀ v i, (d.slab r h).terminal v = some i →
      (d.slab r h).bit v (d.runs r a v) = x i) ↔ lab a = x := by
  constructor
  · intro e
    funext i
    exact (d.column_bit h a i).symm.trans (e (topPoint h i) i ((terminal_at h _ _).mpr rfl))
  · rintro rfl v i hv
    have : v = topPoint h i := (terminal_at h _ _).mp hv
    subst v
    exact d.column_bit h a i

lemma at_corner (h : b ≤ m+1) (a : α) (hu : ∀ a, |wt a| ≤ 1) :
    ∏ᶠ v, ((d.slab r h).rule v).wt (d.runs r a v) = wt a := by
  change ∏ᶠ v : Point n m, (if v = (0,0) then price (d.column a v.2) else 1) = wt a
  rw [finprod_eq_prod_of_fintype,Fintype.prod_ite_eq', d.column_price hu]

lemma eval (h : b ≤ m+1) (hu : ∀ a, |wt a| ≤ 1) (x : Fin b → Bool) :
    (d.slab r h).value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  let := c.finite_dom
  rw [Slab.value]
  apply sum_on_support _ (d.inject r)
  · intro a
    have con : (d.slab r h).G.Match (LocalRule.messages (d.slab r h).rule (d.runs r a)) :=
      d.runs_join r a
    exact if_congr ((and_iff_right con).trans (d.output_test r h x a))
      (d.at_corner r h a hu) rfl
  · intro f nz
    split at nz
    · rename_i hp
      exact d.unique_run r f hp.1
    exact (nz rfl).elim

end SumProductProof.First.Display

end

