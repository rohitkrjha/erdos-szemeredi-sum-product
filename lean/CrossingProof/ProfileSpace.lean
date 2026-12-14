import CrossingProof.ProfileData

/- Chapter 8. §8.4. Count possible labeled neighborhoods with one copy of each neighboring label and a reciprocal port number. This bound applies before either local test. -/
set_option autoImplicit false
set_option maxHeartbeats 1360000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable [Finite D]
set_option exponentiation.threshold 1200 in
lemma footprint {e : ℕ} (hb : b ≤ n) (h : Nat.card p.sep.alphabet ≤ (n+2)^e) :
    (Nat.card p.Tile + 2)^K ≤ overhead K e n Z (Nat.card D) := by
  have card : Nat.card (Finset.Icc (-(Z:ℤ)) (Z:ℤ)) = 2*Z+1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe,Int.card_Icc]
    omega
  let z := (n+1)*(2*((K+1)*(2*Z+1)^Nat.card D))*((n+n+2)^1000*(n+2)^e)
  have cert : Nat.card p.cert.alphabet ≤ (n+n+2)^1000 := p.cert.card.trans (by gcongr)
  have bound : Nat.card p.Label ≤ z := by
    unfold Label Profile z
    simp only [Nat.card_prod,Nat.card_fun,Nat.card_fin,card,
      show Nat.card Bool = 2 by simp,show Nat.card (Option (Fin b)) = b+1 by simp]
    gcongr
  have tile : Nat.card p.Tile ≤ Nat.card (Env p.Label) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  rw [Env.card] at tile
  change _ ≤ (z*(z*4)^4+2)^K
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (tile.trans (by gcongr)) 2) _

end SumProductProof.Grammar.Reset

end

