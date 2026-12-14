import PriceDescent
import WeightedOutput

/- Chapter 7. Normalize one power of a supplier to its actual length. Every price and every real norm uses the same integer grade. -/
set_option autoImplicit false
set_option maxHeartbeats 1780000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

structure Slice (g : Stretch i) (C : Menu S) (w n : ℕ)
    (P : Board R X) [Finite X] (f : X → ℤ) where
  J : Type
  [finite : Fintype J]
  den : ℕ
  pos : 0 < den
  term : J → X → ℤ
  grade : J → ℤ
  total : (den:ℤ) • f = ∑ j, term j
  price : ∀ j, Below g C n (grade j) P (term j)
  norm : ∀ j, Arch (term j) (log den - 32*w*n + g.γ*grade j)

attribute [instance] Slice.finite

def slice {U : Pack R}
    (u : Layer g.z g.μ g.γ U (fun q => g.s q * q (C^n)) (n*(-32*(w:ℝ))) k l) :
    Slice g C w (l*n) (U.B.pow l) (tpow U.x l) where
  J := u.J
  den := u.d
  pos := u.pos
  term := u.term
  grade := u.grade
  total := u.total
  price := by
    intro j q
    refine (u.cost j q).trans (WithBot.coe_le_coe.mpr ?_)
    rw [q.power,Nat.cast_mul]
    exact le_of_eq (by ring)
  norm := by
    intro j
    refine (u.size j).mono ?_
    rw [Nat.cast_mul]
    exact le_of_eq (by ring)

lemma slice_count {U : Pack R}
    (u : Layer g.z g.μ g.γ U (fun q => g.s q * q (C^n)) (n*(-32*(w:ℝ))) k l) :
    Fintype.card (slice (g:=g) (C:=C) (n:=n) (w:=w) u).J ≤ (l+1)^k := u.small

end Ledger.Lift

end

