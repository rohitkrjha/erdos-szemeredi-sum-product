import IndependentResults

/- Recheck the exact four statements in a fresh file. In the iterated statement
the finite sets are written as images of all functions from Fin h, allowing
repetitions. These examples introduce no alternative definitions. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Finset Module
open scoped Classical Pointwise

example :
    ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ (A B C : Finset F) (N : ℝ), (N₀:ℝ) ≤ N →
    (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C) :=
  IndependentResults.mixed

example :
    ∀ (d h : ℕ), 2 ≤ h → ∀ (ε : ℝ), 0 < ε → ∃ c : ℕ, 0 < c ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ A : Finset F, A.Nonempty →
    (#A:ℝ)^((h:ℝ)-ε) ≤ (c:ℝ)*max
        (#((Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i):ℝ)
        (#((Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i):ℝ) :=
  IndependentResults.iterated

example :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (A B C : Finset ℤ) (N : ℝ),
    (N₀:ℝ) ≤ N → (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C) :=
  IndependentResults.integers

example :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ A : Finset ℤ, N₀ ≤ #A →
    (#A:ℝ)^(2-ε) < max (#(A+A):ℝ) (#(A*A):ℝ) :=
  IndependentResults.erdos_szemeredi

#check IndependentResults.mixed
#check IndependentResults.iterated
#check IndependentResults.integers
#check IndependentResults.erdos_szemeredi
