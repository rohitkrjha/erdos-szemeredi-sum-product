import PriceWindow
import PanelFlag

/- An exact penalty for a single discrepancy, with a controlled gap outside the requested interval. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology Menu
open scoped Pointwise
variable {S : Type} {p q : Tariff S} {C D U X Y : Menu S} {c t δ : ℝ} {V : Tariff S → Prop}

lemma penalty_one (hu : 0 < p U) (ht : 0 < δ) (c : ℝ) (X : Menu S) :
    ∃ M N : Menu S, p M = p N ∧ (∀ q : Tariff S, q N ≤ q M) ∧
      ∀ q : Tariff S, q U = p U → q M ≤ q N + c → |q X - p X| ≤ δ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 ((p U + c) / δ))
  have a : (0:ℝ) < n := (le_max_left ..).trans_lt hn
  have b := (div_lt_iff₀ ht).mp ((le_max_right ..).trans_lt hn)
  let z := (n:ℝ)*p X/p U
  let k := ⌊z⌋₊
  have z0 : 0 ≤ z := div_nonneg (mul_nonneg a.le (p.positive _)) hu.le
  have lo : (k:ℝ)*p U ≤ n*p X := (le_div_iff₀ hu).mp (Nat.floor_le z0)
  have hi : (n:ℝ)*p X < (k+1:ℝ)*p U := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one z)
  let B := X^n * U^(k+1)
  let L := X^n * X^n
  let R := U^k * U^(k+1)
  refine ⟨alt B (alt L R),B,?_,fun q => by rw [q.either];exact le_max_left ..,?_⟩
  · rw [p.either,p.either,max_eq_left]
    apply max_le
    · simp only [L,B,p.times,p.power,Nat.cast_add,Nat.cast_one]
      linarith only [hi]
    simp only [R,B,p.times,p.power]
    linarith only [lo]
  intro q hq h
  rw [q.either,q.either,max_le_iff,max_le_iff] at h
  simp only [L,B,R,q.times,q.power,hq,Nat.cast_add,Nat.cast_one] at h
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_right₀ a).mp
    linarith only [b,h.2.2,hi]
  apply (mul_le_mul_iff_right₀ a).mp
  linarith only [b,h.2.1,lo]


end
end Ledger
