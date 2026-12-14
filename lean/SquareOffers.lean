import SquareFactors

/- Two pairings of the four boundary sites as a menu of alternative supplies. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

def edge (s t : Site) := Tile.edge s t (Fin 2)

lemma powered (s t : Site) (w : ℕ) :
    edge s t ^ w = Tile.make (Pack.line s t (Label w)) := by
  change Tile.edge s t (Fin 2) ^ w = Tile.edge s t (Label w)
  rw [Tile.edge_diag,Tile.edge_diag,Tile.diag_power]
  apply Tile.diag_eq
  exact Fintype.equivOfCardEq (by simp [Label])

def cross := edge 0 2 * edge 1 3
def horiz := edge 0 1 * edge 2 3
def vert := edge 1 2 * edge 0 3
def offers := alt (just horiz) (just vert)
abbrev target (w : ℕ) := pair 0 2 1 3 w

lemma cross_power (w : ℕ) : cross ^ w = Tile.make (target w) := by
  rw [cross,mul_pow,powered,powered]
  rfl

lemma sources (u v : ℕ) : horiz ^ u * vert ^ v = Tile.make (supply u v) := by
  rw [horiz,vert,mul_pow,mul_pow,powered,powered,powered,powered]
  rfl

lemma built {x : Tile Site} (h : x ∈ (offers^w).val) :
    ∃ u v : ℕ, u+v=w ∧ x = horiz ^ u * vert ^ v := by
  induction w generalizing x with
  | zero =>
    rw [pow_zero] at h
    exact ⟨0,0,rfl,by rw [Finset.mem_singleton.mp h,pow_zero,pow_zero,mul_one]⟩
  | succ w ih =>
    rw [pow_succ] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := Menu.mem_mul.mp h
    obtain ⟨u,v,e,rfl⟩ := ih hx
    simp only [offers,alt_val,just_val,Finset.mem_union,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact ⟨u+1,v,by omega,by rw [pow_succ];ac_rfl⟩
    exact ⟨u,v+1,by omega,by rw [pow_succ,mul_assoc]⟩


end
end Ledger.Square
