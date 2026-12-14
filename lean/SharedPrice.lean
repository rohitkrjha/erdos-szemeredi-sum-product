import MaximumPrice
import LogDiagonal

/- Costs of shared indices depend only on the set of incident sites and the alphabet size. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable (p : Tariff S)
def width (D : Finset S) :=
  p.tile (Tile.diag (Subtype.val : ↥D → S) (Fin 2)) / log 2

lemma width_pos (D : Finset S) : 0 ≤ p.width D :=
  div_nonneg (p.tile_pos _) (Real.log_nonneg (by norm_num))

lemma width_mono {D L : Finset S} (h : D.Nonempty) (k : D ⊆ L) :
    p.width D ≤ p.width L := by
  let := h.to_subtype
  let := (h.mono k).to_subtype
  unfold width
  refine div_le_div_of_nonneg_right (p.tile_mono (Tile.diag_sites ?_ _)) (by positivity)
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x,k x.property⟩,rfl⟩

lemma diag_width [Finite J] [Nonempty J] {D : Finset S} {u : J → S} (e : Set.range u = ↑D)
    (X : Type) [Finite X] [Nonempty X] :
    p.tile (Tile.diag u X) = p.width D * log (Nat.card X) := by
  have t : D.Nonempty := by
    obtain ⟨s,hs⟩ := Set.range_nonempty u
    exact ⟨s,e.le hs⟩
  let := t.to_subtype
  have g : Set.range (Subtype.val : ↥D → S) = Set.range u := by rw [e];exact Subtype.range_val
  rw [p.diag_log]
  unfold width
  have m : p.tile (Tile.diag u (Fin 2)) = p.tile (Tile.diag (Subtype.val : ↥D → S) (Fin 2)) :=
    le_antisymm (p.tile_mono (Tile.diag_sites g.ge _)) (p.tile_mono (Tile.diag_sites g.le _))
  rw [m]

lemma diag_image [Fintype J] [Nonempty J] (u : J → S) (X : Type) [Finite X] [Nonempty X] :
    p.tile (Tile.diag u X) = p.width (Finset.univ.image u) * log (Nat.card X) :=
  p.diag_width (by simp) X

lemma pull_width (φ : R → S) (D : Finset R) (hd : D.Nonempty) :
    (p.pull φ).width D = p.width (D.image φ) := by
  let := hd.to_subtype
  have e : Set.range (φ ∘ (Subtype.val : ↥D → R)) = ↑(D.image φ) := by
    ext s
    simp
  rw [width,p.pull_tile,Tile.diag_send,p.diag_width e]
  simp only [Nat.card_fin,Nat.cast_ofNat]
  exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

end
end Ledger.Tariff
