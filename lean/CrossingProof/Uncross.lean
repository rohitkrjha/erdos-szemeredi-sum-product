import CrossingProof.SideWires

/- Chapter 8. §8.2. The new polygon obeys the previous site budget, loses at least twice the extracted width in energy and has the stated table. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon.Spot

open Crossing
variable {N w s k : ℕ} {P : Polygon N w s}
variable (j : P.Spot k) (t : Term k)

lemma size {C B : ℕ} (hk : k ≤ w) (h : P.Small C) (g : t.Small B)
    (x : (j.New t).el) : |j.updated t x| ≤ 2^((C+4*B+4)*w) := by
  rw [updated,abs_mul]
  apply le_trans (mul_le_mul (h.weight _) (j.weight_bound t g ..) (abs_nonneg _) (by positivity))
  rw [← pow_add]
  apply pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
  have z := Nat.mul_le_mul_left (4*B) hk
  rw [add_mul,add_mul,← mul_assoc]
  omega

lemma child {C B : ℕ} (hk : k ≤ w) (h : P.Small C) (g : t.Small B) :
    ∃ Q : Polygon N w s, Q.Small (C+4*B+4) ∧ Q.energy+2*k ≤ P.energy ∧
      ∀ x, Q.eval x = ∑ y : P.Ω.el, j.kernel (x,y) * j.resolved t (x,y) := by
  obtain ⟨W,a,b⟩ := j.sides t
  let Q : Polygon N w s := ⟨j.Extra t,W,j.updated t,j.sep t⟩
  have lower : Q.energy + 2*k ≤ P.energy := by
    change W.cost _ + 2*k ≤ P.web.cost _
    rw [b,j.cost,add_assoc]
    exact Nat.add_le_add_left (j.q.drop t.width) _
  refine ⟨Q,⟨?_,j.size t hk h g,?_⟩,lower,?_⟩
  · change Fintype.card (P.Ω.el × (j.aux t).el) ≤ _
    rw [Fintype.card_prod]
    apply (Nat.mul_le_mul h.card (j.aux_card t)).trans
    rw [← pow_add,add_mul,add_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro i
    apply le_trans _ (h.load i)
    change W.cost (inc i) ≤ _
    rw [b,j.cost,Quad.horiz_inc,Quad.vert_inc,← add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ t.width) _
  intro x
  change (∑ y : P.Ω.el × Tuple t, if W.Ok (x,y) then
    P.g (x,y.1) * j.weight t (x,y.1) y.2 else 0) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  erw [j.contract t (x,y),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [kernel,ite_mul,zero_mul]
  simp only [mul_ite,mul_zero,← ite_and]
  exact if_congr (a (x,y,r)) rfl rfl

end SumProductProof.Patch.Polygon.Spot

end

