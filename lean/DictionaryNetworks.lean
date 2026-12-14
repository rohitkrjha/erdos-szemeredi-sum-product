import WordNetworks
import SquareRestrictions
import SquareOffers

/- Uniform exponential size of the networks needed for any one output dictionary. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}
variable {P : Board Site X} {Q : Board Site Y} {f : X → ℤ} {g : Y → ℤ} {s : Site}
    {A : Table X ℤ u v} {A' : Table Y ℤ i j} {U V : Pack Site}
variable {x : Tile Site} {D : Finset (ℕ × Tile Site)}

lemma certificate (h : Gives (offers^n) x) : ∃ c : ℕ, Supported x n c := by
  obtain ⟨y,h,g⟩ := h
  obtain ⟨u,v,rfl,rfl⟩ := built h
  rw [sources,← Tile.make_read x] at g
  have a := Tile.make_le.mp g
  exact from_supply (P:=x.read.B) (f:=x.read.x) a

theorem network (h : Valid D offers) : ∃ c : ℕ,
    ∀ {n : ℕ} {X : Type} [Finite X] {P : Board Site X} {f : X → ℤ}, Outputs D n P f → Has P f n (c*n) := by
  choose d e using fun t : ↥D => certificate (h _ t.2).2
  let c := Finset.univ.sup d
  have u (t : ↥D) : d t ≤ c := Finset.le_sup (f:=d) (Finset.mem_univ t)
  have b (t) (ht : t ∈ D) : Supported t.2 t.1 (c*t.1) := by
    have r := (u ⟨t,ht⟩).trans (Nat.le_mul_of_pos_right c (h t ht).1)
    exact Has.mono (e ⟨t,ht⟩) r
  exact ⟨c,fun {_ _ _ _ _} u => outputs b u⟩


end
end Ledger.Square
