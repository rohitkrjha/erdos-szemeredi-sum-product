import SharedClassSum

/- Comparison of a sum with its alternatives and the common index. The overhead has zero exponential rate. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S X Y I J : Type} [Finite X] {P : Board S X} {f : X → ℤ}
    {v : I → X → ℤ} {A B : Menu S} {n : ℕ}

variable [Fintype I] [Nonempty I] [Finite J] [Nonempty J] {u : J → S}

lemma sum_expansion (hs : P.supp ⊆ Set.range u) (h : ∀ i, v i ≠ 0)
    (ha : ∀ i, Tile.make (Pack.letter P (h i)) ∈ A.val) (ht : (∑ i, v i) ≠ 0)
    (n : ℕ) :
    Menu.Pieces ((Menu.just (Tile.make (Pack.letter P ht)))^n)
      ((A * Menu.just (Tile.diag u I))^n) (((n:ℝ)+1)^Fintype.card I) := by
  rw [← map_pow,← Tile.block]
  apply Menu.Pieces.choice
  refine ⟨I → Fin (n+1),inferInstance,fun d => ∑ t, sliceWord v d t,?_,
    sliceBuilt hs h ha,?_⟩
  · simp
  change (Int.cast ∘ tpow (∑ i, v i) n : (Fin n → X) → ℚ) =
    ∑ d : I → Fin (n+1), ∑ t, sliceWord v d t
  rw [multi_sum,Finset.sum_comm]
  apply funext
  intro z
  simp only [Finset.sum_apply,Function.comp_apply,Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [sliceWord,ite_apply]

lemma sum_compare (hs : P.supp ⊆ Set.range u) (h : ∀ i, v i ≠ 0)
    (ha : ∀ i, Tile.make (Pack.letter P (h i)) ∈ A.val) (ht : (∑ i, v i) ≠ 0) :
    Menu.Compare (Menu.just (Tile.make (Pack.letter P ht)))
      (A * Menu.just (Tile.diag u I)) := by
  apply Menu.compare_expansions
  intro δ hd
  obtain ⟨n,hp,hq⟩ := Menu.subexp hd _ (Fintype.card_pos (α:=I))
  exact ⟨n,hp,(sum_expansion hs h ha ht n).bigger hq⟩

end
end Ledger
