import GridSupply
import ExtraSupply

/- Chapter 7. The side is fixed, the resolution can grow. The quadratic saving and the same number of factors of two dominate any prescribed linear cost. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace Ledger.Smooth.Layout
open Real (log exp)

open Menu
open scoped Pointwise
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E} {T : Pack E}
    {S : Type} {j m A : ℕ} {l : Layout p T} {q : Tariff S}
    {i : E → S} {f : Fork p T} {b : l.Choice A}
    (o : ∀ q : Tariff S, Offer f b j i q)

open Filter

def widthAt (l : Layout p T) (b : l.Choice A) (j : ℕ) := b.k*(l.H*j)^2

omit [NormedSpace ℝ E] in
lemma wide_enough (b : l.Choice A) (j : ℕ) : j*j ≤ l.widthAt b j := by
  have e := Nat.le_mul_of_pos_left j l.side.1
  rw [widthAt,sq]
  exact (Nat.mul_le_mul e e).trans (Nat.le_mul_of_pos_left _ b.pos)

omit [NormedSpace ℝ E] in
lemma room (b : l.Choice A) (k K : ℕ) (a c : ℝ) (hc : 0 ≤ c) :
    ∃ j m : ℕ, 0 < j ∧ 0 < m ∧ j = l.a*m ∧
      K*(j*k) ≤ l.widthAt b j ∧ l.rate A j b a ≤ 0 ∧
        ((j*k:ℕ):ℝ)*c + l.rate A j b a ≤ -32 * l.widthAt b j := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (↑(K*k+1):ℝ)
    ((k:ℝ)*c + b.k*A*l.centers.card + a))
  let j := l.a*m
  have e : K*k+1 ≤ m := by exact_mod_cast ((le_max_left ..).trans hm.le)
  have h : m ≤ j := Nat.le_mul_of_pos_left _ l.groups.pos
  have r : K*(j*k) ≤ l.widthAt b j := by
    rw [Nat.mul_left_comm]
    exact (Nat.mul_le_mul_left j (show K*k ≤ j by omega)).trans (wide_enough b j)
  have t : (k:ℝ)*c + b.k*A*l.centers.card + a ≤ j :=
    (le_max_right _ _).trans (hm.le.trans (Nat.cast_le.mpr h))
  have q : (j:ℝ)*j ≤ l.widthAt b j := by exact_mod_cast wide_enough b j
  have w : ((j*k:ℕ):ℝ)*c + l.rate A j b a ≤ -32 * l.widthAt b j := by
    unfold rate widthAt at *
    push_cast at q ⊢
    linarith only [q,mul_le_mul_of_nonneg_right t (Nat.cast_nonneg j),mul_self_nonneg (j:ℝ)]
  refine ⟨j,m,by omega,by omega,rfl,r,?_,w⟩
  linarith only [w,Nat.cast_nonneg (α:=ℝ) (l.widthAt b j),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) (j*k)) hc]

end Ledger.Smooth.Layout

end

