import ThroughEndpoint
import RestoreWire
import HalfLengths

/- The midpoint estimate with a fixed additive loss. Using grouped
powers below will remove that loss. -/
set_option autoImplicit false
set_option maxHeartbeats 980000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [Fintype I] [Finite Z]
    {H : Book S} {p : ℕ} {ρ h k c : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b : S} {D : Finset S}

namespace Balance
variable (M : Balance I (dist a b) c)

lemma up_middle (hg : Geometric H) (v : Tight H p ρ F (atSite b I C) x k) :
    Tight H p ρ F (wired (center a b) a b I M.R C) (M.up x)
      (k+c/2+H.cost a b M.R) := by
  refine (v.send a (center a b) M.plus).mono ?_
  rw [hg.first,hg.second,hg.segment,hg.segment]
  linarith only [M.upper]

lemma down_middle (hg : Geometric H) (u : Tight H p ρ F (atSite a I C) x h) :
    Tight H p ρ F (wired (center a b) a b I M.R C) (M.down x)
      (h-c/2+H.cost a b M.R) := by
  refine (u.send b (center a b) M.minus).reverse_ends.mono ?_
  rw [center_symm,hg.first,hg.second,hg.reverse a b,hg.reverse a b,hg.segment,hg.segment]
  linarith only [M.lower]

end Balance

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [Finite Z] in
lemma atSite_supp (I : Type) (ha : a ∈ D) (hs : C.supp ⊆ D) :
    (atSite a I C).supp ⊆ D :=
  (Board.supp_prod ..).trans (Set.union_subset
    ((Board.supp_atom a I).trans (Set.singleton_subset_iff.mpr ha)) hs)

lemma middle_loss (hg : Geometric H) (hab : a ≠ b) (hR : F a b)
    (hz : center a b ∈ D) (hs : C.supp ⊆ D) (hr : Inside D F)
    (u : Tight H p ρ F (atSite a I C) x h) (v : Tight H p ρ F (atSite b I C) x k) :
    Tight H p ρ F (atSite (center a b) I C) x ((h+k)/2+H.toll D) := by
  obtain ⟨M⟩ := balance_exists I (dist_pos.mpr hab) (h-k)
  refine M.recover hR ((M.up_middle hg v).mono (le_of_eq (by ring)))
    ((M.down_middle hg u).mono (le_of_eq (by ring))) ⟨_,hz⟩ ?_ hr
  exact atSite_supp _ hz (hr.extra hs hR M.R)


end
end Ledger
