import CrossingProof.RoundConstants
import CrossingProof.FourFields

/- Chapter 8. §8.4. The new additive acceptance predicate is equivalent, in both directions, to the old tests, the volume ceiling and the three clipping inequalities. -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params

variable (p : Params)
variable {D : Type}

def gate (w N : ℕ) (G : CostGate D) : CostGate (Extended D) where
  slope := four G.slope 0 (-1) 0 1
  limit := four G.limit N (p.L * patchBits w * N) N 0
  τ := .inr .exponent

def tariff (w : ℕ) (G : CostGate D) (old : D → ℤ) (m : ℕ) (e : ℤ) :=
  four old m (-old G.τ) (p.B * p.low w e) (old G.τ + e)

lemma gate_ok {w N S : ℕ} {G : CostGate D} (a : GateOK G S) (hw : 0 < w)
    (h : p.depth w N ≤ S) : GateOK (p.gate w N G) S := by
  have t : p.L * patchBits w * N ≤ S :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))).trans h
  have b : N ≤ S :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos p.lpos (Nat.mul_pos (by decide) hw))).trans t
  refine ⟨four_bound a.slope (by simp) (by simp) (by simp) (by simp),
    four_bound a.limit (by simpa) ?_ (by simpa) (by simp),rfl,rfl⟩
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast t

variable {I : Type} [Fintype I] (w N : ℕ) (G : CostGate D) (j : ℤ)
  (old : I → D → ℤ) (m : I → ℕ) (e : I → ℤ)

lemma sum_low : ∑ i, p.low w (e i) = Finset.card {i | 2*e i ≤ -(p.L:ℤ)*patchBits w} := by
  simp [low]
lemma sum_high : ∑ i, p.high w (e i) = Finset.card {i | 4*(p.B:ℤ)*p.L*patchBits w ≤ e i} := by
  simp [high]
lemma exponent_sum :
    (p.gate w N G).exponent j (∑ i, p.tariff w G (old i) (m i) (e i)) =
      G.exponent j (∑ i, old i) + ∑ i, e i := by
  simp [CostGate.exponent,gate,tariff,four,Finset.sum_add_distrib,add_assoc]

lemma accept_sum :
    (p.gate w N G).Accept j (∑ i, p.tariff w G (old i) (m i) (e i)) ↔
      G.Accept j (∑ i, old i) ∧ ∑ i, m i ≤ N ∧
        Clip p.B p.L (patchBits w) N (G.exponent j (∑ i, old i)) e := by
  rw [CostGate.Accept,forall_fields]
  simp only [gate,tariff,Finset.sum_apply,four,zero_mul,one_mul,add_zero,
    CostGate.Accept,CostGate.exponent,Clip,← sum_low,Finset.sum_neg_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [neg_mul,one_mul,← Nat.cast_sum,← Nat.cast_mul,Int.ofNat_le]
  apply and_congr Iff.rfl
  omega

end SumProductProof.Grammar.Params

end

