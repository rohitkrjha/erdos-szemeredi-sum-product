import CrossingProof.Cube
import CrossingProof.EncodingLists

/- Chapter 8. §8.5. Finite multisets of weighted rows. Count each valid multiset once, including any multiplicities inside it. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  charge : Row → Coord → ℤ
  extCharge : s.pid → Bool → Coord → ℤ
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  key : Row → Key

namespace Soup

attribute [instance] row_fin coord_fin coord_ne key_fin
variable {s : Scale} (A : Soup s)

def exponent (m : Multiset A.Row) := (m.map A.exp).sum
def weights (m : Multiset A.Row) := (m.map A.weight).prod
def charges (m : Multiset A.Row) := (m.map A.charge).sum

structure Valid (x : s.Input) (m : Multiset A.Row) : Prop where
  size : m.card ≤ A.cap
  lo : -(s.D : ℤ) ≤ A.exponent m
  hi : A.exponent m ≤ 0
  charges : ∀ c, A.charges m c + ∑ p, A.extCharge p (x p) c ≤ (A.threshold c).toNat

abbrev Config (x : s.Input) := {m // A.Valid x m}
lemma configs (x : s.Input) : Finite (A.Config x) ∧
    Nat.card (A.Config x) ≤ (Nat.card A.Row + 1)^A.cap :=
  Grammar.finite_card_soup Subtype.val_injective (fun m => m.property.size)
instance (x : s.Input) : Finite (A.Config x) := (A.configs x).1

def term (m : Multiset A.Row) := (2 : ℝ) ^ A.exponent m * A.weights m
def val (x : s.Input) : ℝ := ∑ᶠ m : A.Config x, A.term m.val
def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : A.Config x, if A.exponent m.val = -(i : ℤ) then A.weights m.val else 0

def SmallB := A.cap ≤ s.N * s.B (peak - 10000 * 10000)

end Soup

end SumProductProof

end

