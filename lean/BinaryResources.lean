import CoordinateBound
import ContextRules

/- The binary full-site diagonal is an order unit. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Menu
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R T : Type} {A B C D : Menu S} {x y : Tile S} {m n : ℕ}

variable [Finite S] [Nonempty S]

def base (S : Type) [Finite S] : Menu S := just (Tile.diag (id : S → S) (Fin 2))

lemma compare_cap (A : Menu S) : ∃ n : ℕ, Compare A (base S ^ n) := by
  let M := A.val.sup (fun x => Nat.card x.read.X)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M (by decide : 1 < (2:ℕ))
  refine ⟨n, Refines.compare ?_⟩
  intro x hx
  rw [base, ← map_pow, gives_just,Tile.diag_power]
  have e := Tile.below_diag (u:=id) x.read (fun s _ => ⟨s,rfl⟩)
  rw [Tile.make_read] at e
  refine le_trans e (Tile.diag_label_le _ ?_)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin]
  exact le_trans (Finset.le_sup (f:=fun x : Tile S => Nat.card x.read.X) hx) hn.le

lemma units : Arbiter.UnitRules Compare (base S) := ⟨compare_one,compare_cap⟩

abbrev Price (p : Menu S → ℝ) := Arbiter.RealRule alt Compare (base S) p

end
end Ledger.Menu
