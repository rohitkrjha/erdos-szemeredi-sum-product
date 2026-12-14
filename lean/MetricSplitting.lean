import ManyMovements
import PreservedMidpoint

/- Exterior splitting at two ends of a segment in the wire pseudometric. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [Fintype I] [Finite Z]
    {τ : Tariff S} {p : ℕ} {ρ h k c : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b z : S} {D : Finset S}

lemma Tariff.edge_self (τ : Tariff S) (s : S) (J : Type) [Finite J] [Nonempty J] :
    τ.book.cost s s J = 0 := by rw [τ.edge_book,τ.gap_self,zero_mul]

lemma Tariff.edge_reverse (τ : Tariff S) (s t : S) (J : Type) [Finite J] [Nonempty J] :
    τ.book.cost t s J = τ.book.cost s t J := by
  rw [τ.edge_book,τ.edge_book,τ.gap_swap]
namespace Balance
variable (M : Balance I (τ.gap a b) c)

lemma up_fixed
    (u : Tight τ.book p ρ F (atSite a I C) x h) (v : Tight τ.book p ρ F (atSite b I C) x k) :
    Tight τ.book p ρ F (wired a a b I M.R C) (M.up x) (min h (k+c)+τ.book.cost a b M.R) ∧
    Tight τ.book p ρ F (wired b a b I M.R C) (M.up x) (k+τ.book.cost a b M.R) := by
  rw [← min_add_add_right]
  refine ⟨(u.left b (gram M.plus)).min ((v.send a a M.plus).mono ?_),
    (v.send a b M.plus).mono ?_⟩
  · rw [τ.edge_self,τ.edge_book,τ.edge_book]
    linarith only [M.upper]
  rw [τ.edge_self]
  exact le_of_eq (by ring)

lemma down_fixed
    (u : Tight τ.book p ρ F (atSite a I C) x h) (v : Tight τ.book p ρ F (atSite b I C) x k) :
    Tight τ.book p ρ F (wired a a b I M.R C) (M.down x) (h+τ.book.cost a b M.R) ∧
    Tight τ.book p ρ F (wired b a b I M.R C) (M.down x) (min k (h-c)+τ.book.cost a b M.R) := by
  rw [← min_add_add_right]
  refine ⟨(u.send b a M.minus).reverse_ends.mono ?_,
    ((v.left a (gram M.minus)).reverse_ends.mono ?_).min
      ((u.send b b M.minus).reverse_ends.mono ?_)⟩
  · rw [τ.edge_self,τ.edge_reverse a b]
    exact le_of_eq (by ring)
  · rw [τ.edge_reverse a b]
  rw [τ.edge_self,τ.edge_reverse a b,τ.edge_book,τ.edge_book]
  linarith only [M.lower]

end Balance


end
end Ledger
