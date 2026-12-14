import SupplyBudgets
import OfferedRates

/- Chapter 7. Take the product over all grid origins and append the repeated anchor panels. The number of factors that are even is exactly counted from below by the square of the side. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace Ledger.Smooth.Layout
open Real (log exp)

open Menu
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E} {T : Pack E}
    {S : Type} {j m A : ℕ} {l : Layout p T} {q : Tariff S}
    {i : E → S} {f : Fork p T} {b : l.Choice A}
    (o : ∀ q : Tariff S, Offer f b j i q)

def deals : Stretch (Sum.inl (α:=S) (β:=Grid)) where
  z q := (o q).z
  s q := (o q).s
  pos q := (o q).pos
  scale q := (o q).scale
  μ q := (o q).μ
  nn q := (o q).nn
  γ := f.gamma
  damp := f.damp

abbrev localPrices (q : Tariff S) := (o q).z.pull (liftSite i)

lemma cells_shred :
    Shred (localPrices o) (deals o).μ f.gamma (l.cells j)
      (fun q => (((l.H*j:ℕ):ℝ)^2)*(o q).a) ((((l.H*j:ℕ):ℝ)^2)*(-90)) ((l.H*j)^2) := by
  have each (x : l.Origins j) : Shred (localPrices o) (deals o).μ f.gamma
      (Tile.send (l.stamp (atGrid x)) (Tile.make T)) (fun q => (o q).a) (-90) 1 :=
    Shred.send _ (f.shred (fun q => (o q).labels x))
  have e := Shred.prod Finset.univ (fun x _ => each x)
  have z : Fintype.card (l.Origins j) = (l.H*j)^2 := by simp [Origins,Box,sq]
  simp only [Finset.card_univ,z,Nat.cast_pow,mul_one] at e
  exact e

lemma tether_shred :
    Shred (localPrices o) (deals o).μ f.gamma (l.tether j)
      (fun q => (localPrices o q).tile (l.tether j)) l.centers.card 0 :=
  Shred.flags _ _ (fun c _ => l.occupied j c)

def rate (l : Layout p T) (A j : ℕ) (b : l.Choice A) (a : ℝ) :=
  (b.k:ℝ) * ((((l.H*j:ℕ):ℝ)^2)*(-90) + ((A*j:ℕ):ℝ)*l.centers.card) + j*a

end Ledger.Smooth.Layout

end

