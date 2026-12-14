import CrossingProof.RoundConstants
import CrossingProof.ChoiceTotals

/- Chapter 8. §8.4. Give each part a share of the volume from its old mass, terminals, boundary and exceptional shifts. Retained parts simply lose a level. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D : Type} {b : ℕ} {U : CutDeck b D p.rate p.K} {w Z n : ℕ}

def allowance (d : U.Desc) (w : ℕ) (e : ℤ) : ℕ :=
  d.mass p.q + 4*p.a*p.K*d.terms + p.rate*d.k + p.damage * (p.low w e + p.high w e)

structure AltBounds (w : ℕ) {d : U.Desc} (a : Alt d) : Prop where
  lower : -(p.L:ℤ)*patchBits w ≤ a.e
  upper : a.e ≤ ((p.H:ℤ)+p.M)*patchBits w
  size : a.size ≤ 12*d.size
  heat : ∀ v, a.heat v ≤ p.K
  small : ∀ v, (a.rule v).Small (p.bits w)
  states : ∀ v, Nat.card (a.rule v).state ≤ 2^(1000*(a.heat v+1)*patchBits w)
  shrink : 4*p.a * a.mass p.q ≤ p.allowance d w a.e

lemma wide (h : Ready U w Z n) (r : U.R) : (U.rule r).Small (p.bits w) :=
  (h.small r).mono (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 1000)))

def cooled (d : U.Desc) : Alt d where
  W := d.W
  subs := .refl
  bit v := U.bit (d.row v)
  obs := by
    rw [funext d.layout.term]
    symm
    rw [Knit.obs,← d.tab_row,observations_tab]
    rfl
  heat v := U.heat (d.row v) - 1
  rule := d.rule
  cheap v := U.cheap (d.row v)
  e := 0

lemma order_small : 4*p.a*(p.K+1) ≤ p.q :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 100))
lemma damage_small : 4*p.a*(12*p.K*p.q^p.K) ≤ p.damage := by
  unfold damage
  rw [← mul_assoc,← mul_assoc,show 4*p.a*12 = 48*p.a by ring]
  gcongr
  decide

end SumProductProof.Grammar.Params

end

