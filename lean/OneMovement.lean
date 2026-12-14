import EndpointBounds
import MiddleLoss
import GroupedLeg

/- A set of sites fixes the available wire endpoints for the entire
interpolation. It can be enlarged later. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [Finite I] [Finite Z]
    {H : Book S} {p : ℕ} {ρ h k : ℝ} {D : Finset S} {C : Board S Z}
    {x : I × Z → ℤ} {a b : S}

def withinSet (D : Finset S) (s t : S) : Prop := s ∈ D ∧ t ∈ D

lemma withinSet.inside (D : Finset S) : Inside D (withinSet D) := fun _ _ h => h

lemma withinSet.more {A : Finset S} (h : A ⊆ D) (s t : S) :
    withinSet A s t → withinSet D s t := fun e => ⟨h e.1,h e.2⟩

variable [NormedAddCommGroup S] [NormedSpace ℝ S]

lemma first_middle (hg : Geometric H)
    (ha : a ∈ D) (hb : b ∈ D) (hz : center a b ∈ D) (hs : C.supp ⊆ D)
    (u : Tight H p ρ (withinSet D) (atSite a I C) x h)
    (v : Tight H p ρ (withinSet D) (atSite b I C) x k) :
    Tight H p ρ (withinSet D) (atSite (center a b) I C) x ((h+k)/2) := by
  by_cases hab : a = b
  · subst b
    rw [center_same]
    exact (u.min v).mono (by linarith only [min_le_left h k,min_le_right h k])
  apply Tight.group_limit (G:=H.toll D)
  intro n
  let _ := Fintype.ofFinite I
  exact (middle_loss hg hab (show withinSet D a b from ⟨ha,hb⟩) hz ((C.supp_pow _).trans hs)
    (withinSet.inside D) (u.group n) (v.group n)).mono (le_of_eq (by ring))


end
end Ledger
