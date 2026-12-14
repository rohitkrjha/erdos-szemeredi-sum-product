import CrossingProof.TileEvaluation

/- Chapter 8. §8.6. Panel realization for any finite coded domain. The number of vertices and the width are explicit and independent of the input set. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

open CircuitBook
variable {α : Type} {k w l j b M : ℕ} {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}

lemma circuit_panel (good : c.Fast w k) (expose : (Codec.word _).Easy w c.src l lab)
    (pay : Digits w c.src j wt) (unit : ∀ a, |wt a| ≤ 1)
    (cost : k + (b*l + 2*j) ≤ M) (term : b ≤ M) :
    ∃ s : Slab b, s.Small ((k+M+3)*(M+1)) (max 4 w + 6) ∧
      ∀ x, s.value x = ∑ᶠ a, if lab a = x then wt a else 0 := by
  obtain ⟨d⟩ := display good expose pay (cost.trans (Nat.le_succ M)) le_rfl
  have card : Nat.card (Link c.idx (M+1)) = c.len+M+2+1 := by
    unfold Link
    rw [Nat.card_sum,Nat.card_sum,Nat.card_fin,show Nat.card Bool = 2 by simp]
    unfold Codec.len
    omega
  let r := ((Finite.equivFin (Link c.idx (M+1))).trans (finCongr card)).symm
  have e := term.trans (Nat.le_succ M)
  refine ⟨d.slab r e,(d.small r e).mono (Nat.mul_le_mul_right _ ?_) le_rfl,d.eval r e unit⟩
  have := good.len_le
  omega

end SumProductProof.First

end

