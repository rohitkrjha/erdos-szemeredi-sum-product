import BoardProbeLists

/- Entrywise estimates for the earlier integral stack and for
the much smaller rescaled marked letter. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace ProbeSizes
noncomputable section
open Classical Ledger
open Real (log exp)
open Finset ListArrays ProbeLists GoodTerms
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable (i : Fin N)

include d in
lemma product_bound (hn : 0 < n) (u z : Column d) :
    |(matrix d i z u : ℝ)| ≤ exp (ζ * d.H i / 4) := by
  have hp : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [matrix,Matrix.of_apply,scalar,Int.cast_prod,Finset.abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun j _ => d.bound i j (z j) (u j))).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul]
  congr 1
  field_simp

lemma symbol_bound (hn : 0 < n) (x : Tile (Input d) (Column d) (Output d)) :
    |((tile (left d) (right d) (matrix d i) x : ℤ) : ℝ)| ≤ exp (ζ*d.H i/4) := by
  unfold tile
  split
  · exact product_bound d i hn ..
  simp only [Int.cast_zero,abs_zero];exact (Real.exp_pos _).le

lemma separate (j j' : Option b) (u : d.U) (w : d.W) :
    |(d.S i j u w:ℝ) - (d.S i j' u w:ℝ)| ≤ exp (d.H i) := by
  by_cases e : j = j'
  · rw [e,sub_self,abs_zero];exact (Real.exp_pos _).le
  rcases mul_eq_zero.mp (d.separate i j j' e u w w) with e|e
  · simpa [e] using d.big i j' u w
  simpa [e] using d.big i j u w

lemma first (hn : 0 < n) (x : Cell d) :
    |(target d i x:ℝ)| ≤ exp (ζ*d.H i/4+ζ*d.H i) := by
  rw [distinguished]
  split
  · rw [Int.cast_mul,abs_mul,Real.exp_add]
    exact mul_le_mul (symbol_bound d i hn _) (d.small i _ _) (abs_nonneg _) (Real.exp_pos _).le
  rw [Int.cast_zero,abs_zero]
  exact (Real.exp_pos _).le

lemma earlier {c : ℝ} (hn : 0 < n) (hc : 0 ≤ ζ)
    (h : ∀ j < i, (ζ+2)*d.H j ≤ c) (x : Cell d) :
    |(old d i.val x:ℝ)| ≤ exp c := by
  rw [ordinary]
  split
  · rename_i hj
    rw [Int.cast_mul,Int.cast_sub,abs_mul]
    refine (mul_le_mul (symbol_bound d _ hn _) (separate d _ _ _ _ _) (abs_nonneg _)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    exact le_trans (by nlinarith [d.positive x.2.1.1]) (h x.2.1.1 hj)
  rw [Int.cast_zero,abs_zero]
  exact (Real.exp_pos _).le

end
end ProbeSizes
