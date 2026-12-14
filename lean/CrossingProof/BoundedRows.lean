import CrossingProof.CubeCode
import CrossingProof.TwosComplement

/- Chapter 8. §8.5. Local specifications. Allow all output bits of a row to share the same lookup gates. The threshold and every digit of a posting are included. The host ignores any auxiliary grouping key. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

def postAt {C : Type*} (c : C) (z : ℤ) : C → ℤ := fun u => if u = c then z else 0
@[simp] lemma postAt_zero {C : Type*} (c : C) : postAt c 0 = 0 := by ext; simp [postAt]

namespace Soup

variable {s : Scale} {σ : Type}

abbrev fields (s : Scale) := s.B 1000000
abbrev gates (s : Scale) := s.B 10000000
abbrev fan (s : Scale) := s.B 2500

structure Postings (A : Soup s) (charge : σ → A.Coord → ℤ) where
  dst : Fin (fields s) → σ → A.Coord
  amount : Fin (fields s) → σ → ℤ
  small : ∀ j t, (amount j t).natAbs ≤ 2^(fields s)
  spec : ∀ t, charge t = ∑ j, postAt (dst j t) (amount j t)

def Postings.outputs {A : Soup s} {q : σ → A.Coord → ℤ} (p : A.Postings q)
    (c : Codec A.Coord) : Signals σ := ⋃ j,
  c.ofFn (p.dst j) ∪ {fun t => A.threshold (p.dst j t)} ∪ lowBits (fields s + 2) (p.amount j)

abbrev inputCodec (s : Scale) := s.pidCodec.prod Codec.bool

structure BoundedData (A : Soup s) where
  row : Codec A.Row
  coord : Codec A.Coord
  row_len : row.len ≤ fields s
  coord_len : coord.len ≤ fields s
  row_fast : row.Fast (fan s) (gates s)
  exp_small : ∀ t, (A.exp t).natAbs ≤ 2^(fields s)
  ordinary : A.Postings A.charge
  outside : A.Postings (fun p : s.pid × Bool => A.extCharge p.1 p.2)
  run : Makes (fan s) row.src (gates s)
    (ordinary.outputs coord ∪ lowBits 2 A.weight ∪ lowBits (fields s + 2) A.exp)
  ext : Makes (fan s) (inputCodec s).src (gates s) (outside.outputs coord)

def Bounded (A : Soup s) := Nonempty A.BoundedData
end Soup

def HostDiagonal : Prop :=
  ∀ᶠ s in Scale.large, ∃ F : Host s, F.Fast ∧
    ∀ A : Soup s, A.SmallB → A.Bounded → ∃ x, F.val x = 1 + A.val x

end SumProductProof

end

