import PriceHomogeneity

/- Diminishing increments give the union inequality whenever the sets overlap. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} {p : Tariff S} {A B I : Finset S}

def Increment (p : Tariff S) :=
  ∀ ⦃I A : Finset S⦄, I.Nonempty → I ⊆ A → ∀ z,
    p.width (insert z A) + p.width I ≤ p.width A + p.width (insert z I)

lemma Increment.union (h : Increment p) (hi : I.Nonempty) (ia : I ⊆ A) (ib : I ⊆ B) :
    p.width (A ∪ B) + p.width I ≤ p.width A + p.width B := by
  have e (D : Finset S) :
      p.width (A ∪ D) + p.width I ≤ p.width A + p.width (I ∪ D) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert z D _ ih =>
      have k : I ∪ D ⊆ A ∪ D := Finset.union_subset_union ia (Finset.Subset.refl _)
      have t := h (hi.mono Finset.subset_union_left) k z
      rw [Finset.union_insert,Finset.union_insert]
      linarith only [ih,t]
  simpa only [Finset.union_eq_right.mpr ib] using e B


end
end Ledger
