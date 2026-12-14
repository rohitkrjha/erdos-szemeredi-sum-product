import CrossingProof.BlockLoad

/- Chapter 8. §8.3. Collapsing a star can only remove edges. The attached load is charged to edges incident to its center. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {V I : Type} [DecidableEq I] [Fintype V] [Fintype I] {G : Map V} {p n : V → I} {Q : ℕ} {f : I → I}

lemma degree_merge (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter,sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_ite_eq]
  simp only [mem_filter,mem_univ,true_and]
  split
  next h =>
    refine sum_congr rfl fun k _ => ?_
    by_cases e : p v = p (G.flip (v,k)).1
    · simp [e]
    simp [h,e,ne_comm]
  rfl

lemma load_merge (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  unfold load
  rw [← sum_filter,sum_add_distrib,← mul_sum,degree_merge,← sum_filter]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  unfold vol
  conv_rhs => rw [sum_comm]
  simp

lemma Step.load_le (a : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 65 * load G p Q i := by
  apply (load_merge ..).trans
  calc
    _ ≤ ∑ j, ((if i = j then load G p Q j else 0) + 64*Q*wt G p i j) := by
      apply sum_le_sum
      intro j _
      by_cases e : f j = i
      · rw [ite_eq_left e]
        by_cases h : i = j
        · rw [ite_eq_left h];omega
        rw [ite_eq_right h,zero_add,wt_symm,← e]
        exact (a.heavy j (e.symm ▸ h : f j ≠ j)).2
      rw [ite_eq_right e];omega
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq,← mul_sum]
      simp only [mem_univ,↓reduceIte,mul_assoc,load,degree]
      omega

end SumProductProof.Separator

end

