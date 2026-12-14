import CrossingProof.VolumeShare

/- Chapter 8. §8.4. On a clean terminal-free part use a bounded patch. Exceptional shifts spend one damage allowance. All other replacements use at most three level-zero vertices per exposed port. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D : Type} {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

variable (d : U.Desc) (hd : d.terms = 0)
  (t : Patch.Piece d.k) (ht : t.Bounds p.K p.M p.L p.H (patchBits w))

def fresh : Alt d where
  W := {
    V := Fin t.n
    finite := inferInstance
    nonempty := ⟨(t.leg ⟨0,d.k_pos hd⟩).1⟩
    G := t.G
    conn := t.preconn
    stub := t.leg
    inj := t.inj
    fixed := t.fixed
    terminal _ := none
    term_fixed := by simp
    sep := by simp }
  subs := .replace _ (d.terms_zero.mp hd) (fun _ => rfl) d.layout.lift t.disk
  bit _ := false
  obs := ((observations_eq_zero ..).mpr (fun _ _ => rfl)).trans (Multiset.card_eq_zero.mp hd).symm
  heat _ := if p.low w t.e + p.high w t.e = 0 then 0 else p.K
  rule := t.rule
  cheap v := (ht.wide v).wt
  e := t.e

lemma fresh_size : t.n ≤ 12*d.size := by
  have := t.size
  have := d.k_le
  omega
lemma fresh_bounds : p.AltBounds w (p.fresh d hd t ht) where
  lower := ht.lower
  upper := ht.upper
  size := by
    change Nat.card (Fin t.n) ≤ _
    rw [Nat.card_fin]
    exact p.fresh_size d t
  heat v := by dsimp only [fresh]; split <;> omega
  small v := ht.wide v
  states v := by
    change Nat.card (t.rule v).state ≤ 2^(1000*((if _ then _ else _)+1)*patchBits w)
    split
    next h => exact (ht.narrow (p.mild h).1 (p.mild h).2 v).card
    exact (ht.wide v).card
  shrink := by
    unfold allowance Alt.mass
    dsimp only [fresh]
    rw [Multiset.sum_tab,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
    split
    · rw [pow_zero,mul_one]
      have a : 4*p.a*t.n ≤ p.rate*d.k := by
        apply (Nat.mul_le_mul_left _ t.size).trans
        rw [← mul_assoc,show 4*p.a*3 = 12*p.a by ring]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 12 ≤ 100))
      omega
    next h =>
      have a : t.n ≤ 12*p.K := (p.fresh_size d t).trans (Nat.mul_le_mul_left _ d.small)
      have b := (Nat.mul_le_mul_left (4*p.a) (Nat.mul_le_mul_right (p.q^p.K) a)).trans p.damage_small
      exact (b.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h))).trans (Nat.le_add_left ..)

end SumProductProof.Grammar.Params

end

