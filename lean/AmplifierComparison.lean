import AmplifierChoice

/- All-price comparison for the filled field with hidden sites. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise

theorem Menu.all_tariffs {S : Type} {A B : Menu S} (h : ∀ p : Tariff S, p A ≤ p B) :
    Compare A B := by
  intro R _ _ f C D
  have k : Compare (send f A) (send f B) := compare_of_prices fun _ hp =>
    h ((Tariff.fromPrice hp).pull f)
  simpa only [send_id] using k id C D

namespace Smooth.Layout
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : Tariff E} {T : Pack E}
    {S : Type} {j m : ℕ} {x : Grid}
variable (l : Layout p T) {w : Tariff S} {i : E → S} {g : Grid → S}
variable {c : E} {u : Tariff (E ⊕ Grid)}
variable {A : ℕ}

lemma field_lower (hp : Least p) (hj : 0 < j) (h : l.Ready (u.pull Sum.inl))
    (ha : l.Rate ≤ A*l.margin) :
    (j:ℝ)*((u.pull Sum.inl) (just l.reserve ^ A) + l.Rate) ≤ u.tile (l.fieldTile A j) := by
  have a := l.total hp hj h ha
  rw [Tariff.power,fieldTile,u.tile_mul,u.tile_pow,cells_cost,Nat.cast_mul]
  change (j:ℝ)*(A * (u.pull Sum.inl).tile l.reserve + l.Rate) ≤ _
  unfold Rate
  linarith only [a]

def supply (b : l.Choice A) (j : ℕ) : Menu (E ⊕ Grid) :=
  just (l.fieldTile A j)^b.k * send Sum.inl (b.C^j)

lemma comparison (hp : Least p) (ha : l.Rate ≤ A*l.margin)
    (b : l.Choice A) (hj : 0 < j) :
    Compare (send Sum.inl (b.D^j)) (l.supply b j) := by
  apply Menu.all_tariffs
  intro u
  unfold supply
  rw [u.times,u.power,← u.pull_at,← u.pull_at,Tariff.power,Tariff.power]
  change (j:ℝ)*(u.pull Sum.inl) b.D ≤ b.k*u.tile (l.fieldTile A j) + j*(u.pull Sum.inl) b.C
  rcases b.bounds (u.pull Sum.inl) with ⟨f,_⟩|⟨s,hs,k,f,_⟩
  · exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) (u.tile_pos _))
      (mul_le_mul_of_nonneg_left f (by positivity))
  have g : l.Ready ((u.scale s hs.le).pull Sum.inl) := k
  have t := l.field_lower hp hj g ha
  rw [Tariff.scale_tile] at t
  change (j:ℝ)*(s*(u.pull Sum.inl) (just l.reserve ^ A) + l.Rate) ≤ _ at t
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg j),
    mul_le_mul_of_nonneg_left t (Nat.cast_nonneg b.k)]
end Smooth.Layout


end
end Ledger
