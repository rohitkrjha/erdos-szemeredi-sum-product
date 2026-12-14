import CrossingProof.Tariffs
import CrossingProof.PartitionLayer

/- Chapter 8. §8.4. Summing the part allowances proves the volume drop. The combined exceptional contribution is bounded using the two independent count controls. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

open CutDeck
variable (p : Params)
variable {D I : Type} [Fintype I] {N S w : ℕ} {G : CostGate D} {j : ℤ}

lemma joint_shrink (m k t m' : I → ℕ) (d : ℤ) (e : I → ℤ)
    (hw : 0 < w) (hc : Fintype.card I ≤ N) (hm : ∑ i, m i ≤ N)
    (hk : p.rate * ∑ i, k i ≤ N) (ht : 4*p.a*p.K * ∑ i, t i ≤ N)
    (h : Clip p.B p.L (patchBits w) N d e)
    (he : ∀ i, -(p.L:ℤ)*patchBits w ≤ e i)
    (loc : ∀ i, 4*p.a * m' i ≤ m i + 4*p.a*p.K * t i + p.rate*k i +
      p.damage * (p.low w (e i) + p.high w (e i))) :
    p.a * ∑ i, m' i ≤ N ∧ -(p.depth w N : ℤ) ≤ d + ∑ i, e i := by
  have lo := h.2.1
  have hi := h.high_bound he hc p.lpos (Nat.mul_pos (by decide) hw)
  rw [← sum_low] at lo
  rw [← sum_high] at hi
  have budget : p.damage * ((∑ i, p.low w (e i)) + ∑ i, p.high w (e i)) ≤ N := by
    rw [B,mul_assoc] at lo hi
    rw [mul_add]
    omega
  have g := Finset.sum_le_sum (s:=Finset.univ) fun i _ => loc i
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at g
  rw [mul_assoc 4 p.a] at g
  constructor
  · omega
  unfold depth
  push_cast
  simpa only [neg_mul] using h.lower he hc

end SumProductProof.Grammar.Params

end

