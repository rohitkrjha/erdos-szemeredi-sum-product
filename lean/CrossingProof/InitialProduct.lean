import CrossingProof.StartWeight

/- Chapter 8. §8.4. Shared testing of arbitrary input tuples is exact at stage zero, for every nonpositive outer dyadic exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

variable {I D : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}

namespace Init
variable {u n : ℕ} (S : ∀ i, Slab (b i)) (hb : ∀ i, 0 < b i)
    (hs : ∀ i, (S i).Small n u)

lemma bundle (hj : j ≤ 0) :
    bundleValue (fun i => kit (S i) (hb i) (hs i)) gate x j =
      (2:ℝ)^j * ((∏ i, (S i).value (x i) : ℤ) : ℝ) := by
  have accept : gate.Accept j 0 := fun _ => by simpa [gate] using hj
  simp only [bundleValue,cost,Finset.sum_const_zero,accept,↓reduceIte]
  simp_rw [fun i => value (S i) (hb i) (hs i)]
  rw [Fintype.prod_sum,Int.cast_sum,Finset.mul_sum]
  simp [CostGate.exponent]

lemma budgeted (h : (∑ i, b i)*n ≤ N) (noLower : ∀ d, P d) :
    Budgeted (fun i => kit (S i) (hb i) (hs i)) gate x j q N P := by
  refine fun c _ => ⟨le_trans ?_ h,noLower _⟩
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (mass _ _ _ q (c i)).trans (Nat.le_mul_of_pos_left _ (hb i))
end Init

end SumProductProof.Grammar

end

