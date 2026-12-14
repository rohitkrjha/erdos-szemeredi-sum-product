import SupplyBudgets
import GeneralSimulation

/- Chapter 7. An extra factor on the supply side is paid once per batch, including batches using the other alternative. Thus every supply letter carries an even grid. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {g : Stretch i}
    {A B : Menu R} {C D : Menu S} {a b : ℝ} {n m : ℕ}

def contextPower (A U V : Menu S) (m : ℕ) := alt (A^m * U^m) (V^m)

lemma group_raise (A U V : Menu S) (m : ℕ) :
    Raises (alt (A*U) V) (contextPower A U V m) m :=
  ((Raises.basic A m).mul (Raises.basic U m)).alt (Raises.basic V m)

def extra (i : S → R) (B : Menu R) (U V : Menu S) (k m : ℕ) :=
  alt (B^k * send i (U^m)) (send i (V^m)) * B

lemma extra_compare {L U V : Menu S} {k : ℕ}
    (h : Compare (send i (L^n)) B) :
    Compare (send i (contextPower L U V (n*k))) (extra i B U V k (n*k)) := by
  apply all_tariffs
  intro p
  have e := p.order h
  unfold contextPower extra
  rw [send_alt,map_mul,p.times,p.either,p.either,p.times,p.times,
    pow_mul,map_pow,p.power,p.power]
  exact le_add_of_le_of_nonneg (max_le_max
    (add_le_add_left (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k)) _) le_rfl) (p.positive _)

lemma Backed.extra_run {U V L : Menu S} {k : ℕ} (aU : U.Limited b) (aV : V.Limited b)
    (h : Backed g B (L^n) a m) (ha : a ≤ 0) :
    Backed g (extra i B U V k (n*k)) (contextPower L U V (n*k) * L^n)
      ((n*k:ℕ)*b+a) m := by
  have e := ((h.power k).mul (sent g aU (n*k))).alt (sent g aV (n*k))
  rw [← pow_mul] at e
  refine (e.mul h).weaken (fun _ => le_rfl) ?_ (by omega)
  apply add_le_add_left
  exact max_le (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) ha)) le_rfl

end Ledger

end

