import GradeCounters

/- Chapter 7. Every nonnegative solution of a single homogeneous balance equation splits off a member of a fixed finite list. -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Filter Menu Dyad
open scoped Pointwise
variable {S : Type} {A B C : Menu S} {D E : Finset (ℕ × Tile S)}
    {m n p k : ℕ} {x y : Tile S} {ε : ℝ}
variable {H K : Graded S} {i j : ℤ} {u : Tariff S → ℝ}

namespace Counts

def kept (v : (↥H → ℕ) × ℕ) := 0 < len v.1 ∧ grade v.1 = ↑v.2

lemma large_prod {I : Type 1} (q : Tariff S) (K : Finset I) (f : I → Tile S) :
    q.tile (∏ i ∈ K, f i) = ∑ i ∈ K, q.tile (f i) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert i U h k => rw [Finset.prod_insert h,Finset.sum_insert h,q.tile_mul,k]

lemma price (h : Rated H C u) (v : ↥H → ℕ) (q : Tariff S) :
    q.tile (out v) ≤ len v * q C - u q * grade v := by
  rw [out,large_prod,len,grade,Nat.cast_sum,Int.cast_sum,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [q.tile_pow]
  refine (mul_le_mul_of_nonneg_left ((h a.val a.property).2 q) (Nat.cast_nonneg _)).trans ?_
  push_cast
  exact le_of_eq (by ring)

lemma empty (h : Rated H C u) {v : ↥H → ℕ} (e : len v = 0) : out v = 1 := by
  refine Finset.prod_eq_one (fun a ha => ?_)
  have k := Finset.single_le_sum (f:=fun b : ↥H => v b * b.val.1)
    (fun _ _ => Nat.zero_le _) ha
  have t := (Nat.eq_zero_of_le_zero (le_trans k e.le))
  rw [(mul_eq_zero.mp t).resolve_right (h a.val a.property).1.ne',pow_zero]

end Counts

end Ledger

end

