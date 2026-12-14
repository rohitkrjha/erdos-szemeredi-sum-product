import CrossingProof.BoundedRows
import CrossingProof.ScaleLogs

/- Chapter 8. §8.6. For the first compression we keep the unpadded list, its exact sum, and a per-digit circuit bound. All word lengths and arities here are independent of P, G and the part size exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
noncomputable section
open Classical
namespace SumProductProof.Soup

variable {s : Scale} {σ : Type}

abbrev shortWidth (s : Scale) := s.B 20000
abbrev smallArity (s : Scale) := s.B 400
abbrev bitBudget (s : Scale) := s.B 60000

structure Listing (A : Soup s) (c : Codec A.Coord) (D : Signals σ) (q : σ → A.Coord → ℤ) where
  I : Type
  [finite : Fintype I]
  count : Nat.card I ≤ shortWidth s
  dst : I → σ → A.Coord
  amt : I → σ → ℤ
  small : ∀ i t, (amt i t).natAbs ≤ 2^(shortWidth s)
  spec : ∀ t, q t = ∑ j, postAt (dst j t) (amt j t)
  slot : ∀ i, c.Easy (smallArity s) D (bitBudget s) (dst i)
  bits : ∀ i, Digits (smallArity s) D (bitBudget s) (amt i)
attribute [instance] Listing.finite

structure Brief (A : Soup s) where
  row : Codec A.Row
  coord : Codec A.Coord
  label : Codec A.Key
  row_len : row.len ≤ shortWidth s
  coord_len : coord.len ≤ shortWidth s
  key_len : label.len ≤ shortWidth s
  row_fast : row.Fast (smallArity s) (s.B 952000)
  key_bits : label.Easy (smallArity s) row.src (bitBudget s) A.key
  zero : ∀ i, A.threshold i = false
  exp_small : ∀ t, (A.exp t).natAbs ≤ 2^(shortWidth s)
  exp_bits : Digits (smallArity s) row.src (bitBudget s) A.exp
  wt_bits : Digits (smallArity s) row.src (bitBudget s) A.weight
  entries : A.Listing coord row.src A.charge
  inputs : A.Listing coord (inputCodec s).src (fun p => A.extCharge p.1 p.2)

end SumProductProof.Soup

end

