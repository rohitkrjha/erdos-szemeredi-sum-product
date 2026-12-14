import CommonCopy
import AlphabetOverhead
import WidthIncrements

/- Overlapping diagonals satisfy the price increment inequality. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} {p : Tariff S} {A B I : Finset S}

theorem Tariff.increment (p : Tariff S) : Increment p := by
  intro I A hi ia z
  let := hi.to_subtype
  let := (hi.mono ia).to_subtype
  let u : ↥A → S := Subtype.val
  let e : ↥I → ↥A := fun i => ⟨i.val,ia i.property⟩
  let o : ↥I := Classical.arbitrary _
  have r : Set.range u = ↑A := Subtype.range_val
  have g : Set.range (u ∘ e) = ↑I := Subtype.range_val
  have l : Set.range (more u z) = ↑(insert z A) := by rw [more_image,r,Finset.coe_insert]
  have k : Set.range (more (u ∘ e) z) = ↑(insert z I) := by rw [more_image,g,Finset.coe_insert]
  apply Copy.remove_overhead (I:=↥I) (p.width_pos _)
  intro q hq
  have t := (Copy.copy (q:=q) e u z o).le p
  unfold Copy.input Copy.output at t
  rw [p.cost_mul,p.cost_mul] at t
  have a (J : Type) [Finite J] [Nonempty J] {D : Finset S} {v : J → S}
      (b : Set.range v = ↑D) (K : Type) [Finite K] [Nonempty K] :
      p.cost (Pack.diag v K) = p.width D * log (Nat.card K) := p.diag_width b K
  rw [a _ l,a _ g,a _ r,a _ k,Nat.card_fin] at t
  rw [add_mul]
  exact t


end
end Ledger
