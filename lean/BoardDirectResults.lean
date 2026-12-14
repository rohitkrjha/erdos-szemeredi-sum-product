import BoardDirectRows

/- Mixed and iterated bounds from sparsity of the row samples.
The proof chooses its parameters from one fixed row dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
namespace DirectResults
noncomputable section
open Classical Finset Module ErdosSzemeredi.Corollaries.SumProduct
open scoped Pointwise

variable (src : Ledger.Source)
include src

theorem sparse : FreeRows.Sparse := by
  intro d A hd ha θ hθ _
  obtain ⟨n,hp,hn⟩ := MatrixSavings.exists_large d A hθ
  refine ⟨n,hp,?_⟩
  intro M m hm h
  let b := (M+1)^d + d + 16
  have hb : 2 ≤ b := by unfold b; omega
  have : NeZero (128*b) := ⟨by omega⟩
  have hk : 2*(8*(b+4+1)+16+((M+1)^d+m+1)) ≤ Fintype.card (Fin (128*b)) := by
    rw [Fintype.card_fin]
    unfold b
    omega
  obtain ⟨s,T,_,ht,hc⟩ := SpacedRows.collect h hk
  have hu := IntegerTests.dim_arith hb hm
  exact DirectRows.compare src ha hd hn hb hu.1 hu.2 ht hc

theorem short_lists : ListsToMixed.Short := FreeRows.short (sparse src)

theorem bounds : RealSumProduct.Mixed ∧ RealSumProduct.Iterated ∧
    RealSumProduct.Integers ∧ RealSumProduct.ClassicalBound := by
  obtain ⟨_,h,g⟩ := ListsToMixed.asymptotic_both (short_lists src)
  have hm := RealSumProduct.mixed h
  have hi := RealSumProduct.integers hm
  exact ⟨hm,RealSumProduct.iterated g,hi,RealSumProduct.classical_bound hi⟩

theorem mixed :
    ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ (A B C : Finset F) (N : ℝ), (N₀:ℝ) ≤ N →
    (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C) :=
  (bounds src).1

theorem iterated :
    ∀ (d h : ℕ), 2 ≤ h → ∀ (ε : ℝ), 0 < ε → ∃ c : ℕ, 0 < c ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ A : Finset F, A.Nonempty →
    (#A:ℝ)^((h:ℝ)-ε) ≤ (c:ℝ)*max (#(sums h A):ℝ) (#(prods h A):ℝ) :=
  (bounds src).2.1

theorem integers :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (A B C : Finset ℤ) (N : ℝ),
    (N₀:ℝ) ≤ N → (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C) :=
  (bounds src).2.2.1

theorem erdos_szemeredi :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ A : Finset ℤ, N₀ ≤ #A →
    (#A:ℝ)^(2-ε) < max (#(A+A):ℝ) (#(A*A):ℝ) :=
  (bounds src).2.2.2

end
end DirectResults
