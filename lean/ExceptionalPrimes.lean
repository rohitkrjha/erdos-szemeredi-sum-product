import ClosedBounds
import PaddedMass

/- A fixed nonzero integral tensor cannot be uniformly cheap at
arbitrarily large primes. The exceptional set may depend on the tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 715000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter
variable {S X : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [Finite X]
    {B : Board S X} {x : X → ℤ} {H : Book S} {ρ : ℝ}
    {R : S → S → Prop} {D : Finset S}

lemma Tested.exceptions (t : Tested H) (hg : Geometric H) (hr : 0 < ρ) (hx : x ≠ 0)
    (hD : Inside D R) {g : ℝ} (he : 0 < g) :
    {p : ℕ | p.Prime ∧ Tight H p ρ R B x (H.real B x-g)}.Finite := by
  obtain ⟨u,hu,ha⟩ := Arch.exists_rate x
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_gt (8*ρ*u/(g/2))
  obtain ⟨P,hP,hc⟩ := Set.Infinite.exists_subset_card_eq h n
  have a : ∀ p ∈ P, Ride H p ρ R B x (H.real B x-g/2) := fun p hp =>
    ((hP hp).2 _ (half_pos he)).mono (le_of_eq (by ring))
  have hh := t.pad_bound hg (fun p hp => (hP hp).1) hr hx hu ha (half_pos he) hD a
  rw [hc] at hh
  exact (not_le_of_gt ((div_lt_iff₀ (half_pos he)).mp hn)) hh

lemma Tested.available (t : Tested H) (hg : Geometric H) (hr : 0 < ρ) (hx : x ≠ 0)
    (hD : Inside D R) (B : Board S X) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ a : ℝ, Tight H p ρ R B x a → H.real B x ≤ a+1 := by
  obtain ⟨N,hN⟩ := (t.exceptions (B:=B) hg hr hx hD (show (0:ℝ)<1 by norm_num)).bddAbove
  filter_upwards [eventually_gt_atTop N] with p hp hq a ha
  by_contra! err
  exact (not_le_of_gt hp) (hN ⟨hq,ha.mono (by linarith only [err])⟩)


end
end Ledger
