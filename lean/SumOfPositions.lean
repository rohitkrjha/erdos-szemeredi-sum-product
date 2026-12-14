import PriceHomogeneity

/- Subadditivity for a width on any set of sums. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}
variable {A B D : Finset E} {a b c v : E}

lemma Least.sum_width (h : Least p) (hd : D.Nonempty)
    (f : ∀ z ∈ D, ∃ x ∈ A, ∃ y ∈ B, z = x+y) : p.width D ≤ p.width A + p.width B := by
  let := hd.to_subtype
  choose x hx y hy he using fun z : ↥D => f z z.property
  let X := Finset.univ.image x
  let Y := Finset.univ.image y
  have m : X ⊆ A := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
    exact hx z
  have n : Y ⊆ B := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
    exact hy z
  have k := h.subadd x y (Menu.just (Tile.diag (id : ↥D → ↥D) (Fin 2)))
  have r : (fun i => x i + y i) = (Subtype.val : ↥D → E) := funext fun i => (he i).symm
  rw [r] at k
  have u (a : ↥D → E) : p.pull a (Menu.just (Tile.diag (id : ↥D → ↥D) (Fin 2))) =
      p.width (Finset.univ.image a) * log 2 := by
    change (p.pull a).tile _ = _
    rw [p.pull_tile,Tile.diag_send,Function.comp_id,p.diag_image]
    simp
  rw [u,u,u,show Finset.univ.image (Subtype.val : ↥D → E) = D by ext; simp,← add_mul] at k
  apply (le_of_mul_le_mul_right k (Real.log_pos (by norm_num : (1:ℝ)<2))).trans
  exact add_le_add (p.width_mono (Finset.univ_nonempty.image _) m)
    (p.width_mono (Finset.univ_nonempty.image _) n)


end
end Ledger
