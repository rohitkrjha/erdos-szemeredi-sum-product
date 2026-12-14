import SeriesCut
import LargeModulus

/- An estimate at a single infinite place bounds the number of bad primes.
The same denominator need not work at two different exponents. -/
set_option autoImplicit false
set_option maxHeartbeats 865000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Finset
variable {S X : Type} [Finite X] {H : Book S} {B : Board S X} {D : Finset S}
    {x : X → ℤ} {P : Finset ℕ} {g ρ h u : ℝ}

def joins (P : Finset ℕ) (ρ g : ℝ) (n : ℕ) := ∏ p ∈ P, p^order p ρ g n
lemma joins_pos (hp : ∀ p ∈ P, p.Prime) (ρ g : ℝ) (n : ℕ) : 0 < joins P ρ g n :=
  Finset.prod_pos (fun _p h => pow_pos (hp _ h).pos _)

lemma joins_large (hp : ∀ p ∈ P, p.Prime) (hr : 0 < ρ) (g : ℝ) (n : ℕ) :
    (P.card:ℝ)*n*g ≤ 4*ρ*log (joins P ρ g n) := by
  rw [joins,Nat.cast_prod, Real.log_prod (fun p h => Nat.cast_ne_zero.mpr
    (pow_ne_zero _ (hp p h).ne_zero)),Finset.mul_sum]
  have h := Finset.sum_le_sum (s:=P) fun p hi => order_low (g:=g) (hp p hi) hr n
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at h
  exact h

lemma Plain.combine_primes (hp : ∀ p ∈ P, p.Prime) (hr : 0 < ρ)
    (hD : D.Nonempty) (hL : B.supp ⊆ D) (hg : 0 < g)
    (pa : ∀ p ∈ P, Plain H p ρ B x (h - g)) :
    ∀ᶠ n : ℕ in atTop, ∃ y : (Fin n → X) → ℤ,
      (∀ z, (joins P ρ g n:ℤ) ∣ tpow x n z - y z) ∧
      H.val (B.pow n) y ≤ ↑(n * (h - g/2) + H.width D * log P.card) := by
  have hpa := (Filter.eventually_all_finset P).mpr fun p h =>
    Plain.approximation hg (hp p h) hr hD hL (pa p h)
  filter_upwards [hpa] with n hn
  refine book_crt (m:=fun p => p^order p ρ g n) hD ((B.supp_pow _).trans hL)
    (fun p h => pow_ne_zero _ (hp p h).ne_zero) ?_ hn
  intro p hi q hj h
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp _ hi) (hp _ hj)).mpr h)

lemma Tested.mass (t : Tested H) (hp : ∀ p ∈ P, p.Prime) (hr : 0 < ρ)
    (hx : x ≠ 0) (ha : Arch x u) (hu : 0 ≤ u)
    (hD : D.Nonempty) (hL : B.supp ⊆ D) (hg : 0 < g)
    (pa : ∀ p ∈ P, Plain H p ρ B x (H.real B x - g)) :
    (P.card:ℝ)*g ≤ 8*ρ*u := by
  by_contra! hh
  have hsep : 0 < (P.card:ℝ)*g-8*ρ*u := sub_pos.mpr hh
  obtain ⟨n,⟨y,hy,hz⟩,hi,hk⟩ := ((Plain.combine_primes hp hr hD hL hg pa).and
    ((big hsep (16*ρ)).and (big (show 0 < g/2 by positivity)
      (H.width D*log P.card + (4*H.toll D+2))))).exists
  have hm : 2*((n:ℝ)*u) + 4 ≤ log (joins P ρ g n) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*ρ)
    linarith only [hi,joins_large hp hr g n]
  have hs := t.congruence hD ((B.supp_pow _).trans hL) (joins_pos hp ρ g n) hy
    (mul_nonneg (Nat.cast_nonneg _) hu) (ha.tpow n) hm hz
  rw [H.power,H.val_eq_real B hx,← WithBot.coe_nsmul,nsmul_eq_mul,
    WithBot.coe_le_coe] at hs
  linarith only [hs,hk]

end
end Ledger
