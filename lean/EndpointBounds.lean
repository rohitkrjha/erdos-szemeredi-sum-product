import ThroughEndpoint
import RestoreWire
import HalfLengths

/- At the two endpoints, one of the two routes may simply leave
the moving index at its old site. The sharper of the two bounds is
then available with the same matrix coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [NormedAddCommGroup S] [Fintype I] [Finite Z]
    {H : Book S} {p : ℕ} {ρ h k c : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b : S}

omit [NormedAddCommGroup S] in
lemma Tight.min {X : Type} [Finite X] {B : Board S X} {y : X → ℤ}
    (u : Tight H p ρ F B y h) (v : Tight H p ρ F B y k) :
    Tight H p ρ F B y (min h k) := by
  rcases le_total h k with he|he
  · rw [min_eq_left he]
    exact u
  rw [min_eq_right he]
  exact v

namespace Balance
variable (M : Balance I (dist a b) c)

lemma up_bounds (hg : Geometric H)
    (u : Tight H p ρ F (atSite a I C) x h) (v : Tight H p ρ F (atSite b I C) x k) :
    Tight H p ρ F (wired a a b I M.R C) (M.up x) (min h (k+c)+H.cost a b M.R) ∧
    Tight H p ρ F (wired b a b I M.R C) (M.up x) (k+H.cost a b M.R) := by
  rw [← min_add_add_right]
  refine ⟨(u.left b (gram M.plus)).min ((v.send a a M.plus).mono ?_),
    (v.send a b M.plus).mono ?_⟩
  · rw [hg.self,hg.segment,hg.segment]
    linarith only [M.upper]
  rw [hg.self]
  exact le_of_eq (by ring)

lemma down_bounds (hg : Geometric H)
    (u : Tight H p ρ F (atSite a I C) x h) (v : Tight H p ρ F (atSite b I C) x k) :
    Tight H p ρ F (wired a a b I M.R C) (M.down x) (h+H.cost a b M.R) ∧
    Tight H p ρ F (wired b a b I M.R C) (M.down x) (min k (h-c)+H.cost a b M.R) := by
  rw [← min_add_add_right]
  refine ⟨(u.send b a M.minus).reverse_ends.mono ?_,
    ((v.left a (gram M.minus)).reverse_ends.mono ?_).min
      ((u.send b b M.minus).reverse_ends.mono ?_)⟩
  · rw [hg.self,hg.reverse a b]
    exact le_of_eq (by ring)
  · rw [hg.reverse a b]
  rw [hg.self,hg.reverse a b,hg.segment,hg.segment]
  linarith only [M.lower]

end Balance


end
end Ledger
