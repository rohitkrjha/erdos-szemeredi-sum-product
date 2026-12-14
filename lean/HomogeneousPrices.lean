import ComparisonFromPrices

/- Homogeneous prices, without a normalization, on arbitrary sets of sites. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

structure Tariff (S : Type) where
  value : Menu S → ℝ
  positive (A : Menu S) : 0 ≤ value A
  order {A B : Menu S} : Compare A B → value A ≤ value B
  times (A B : Menu S) : value (A*B) = value A + value B
  either (A B : Menu S) : value (alt A B) = max (value A) (value B)

namespace Tariff
instance : CoeFun (Tariff S) (fun _ => Menu S → ℝ) := ⟨value⟩

variable (p : Tariff S)

def fromPrice [Finite S] [Nonempty S] {q : Menu S → ℝ} (h : Price q) : Tariff S :=
  ⟨q,h.positive,h.order,h.times,h.either⟩

lemma normalized [Finite S] [Nonempty S] (h : p (Menu.base S) = 1) :
    Price p.value := ⟨h,p.positive,p.order,p.times,p.either⟩

def pull (φ : R → S) : Tariff R where
  value A := p (send φ A)
  positive _ := p.positive _
  order h := p.order (Compare.send h φ)
  times _ _ := by rw [map_mul,p.times]
  either _ _ := by rw [send_alt,p.either]

def scale (c : ℝ) (h : 0 ≤ c) : Tariff S where
  value A := c * p A
  positive _ := mul_nonneg h (p.positive _)
  order k := mul_le_mul_of_nonneg_left (p.order k) h
  times _ _ := by rw [p.times,mul_add]
  either _ _ := by rw [p.either,mul_max_of_nonneg _ _ h]

@[simp] lemma pull_at (φ : R → S) (A : Menu R) : p.pull φ A = p (send φ A) := rfl
@[simp] lemma scale_at (h : 0 ≤ c) (A : Menu S) : p.scale c h A = c * p A := rfl

@[simp] lemma neutral : p 1 = 0 := by
  have h := p.times 1 1
  rw [one_mul] at h
  linarith

lemma power (A : Menu S) (n : ℕ) : p (A^n) = n * p A := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,p.times,ih,Nat.cast_succ,add_mul,one_mul]

lemma mono (h : Refines A B) : p A ≤ p B := p.order (Refines.compare h)

def tile (x : Tile S) := p (just x)
def cost (U : Pack S) := p.tile (Tile.make U)

lemma tile_pos (x : Tile S) : 0 ≤ p.tile x := p.positive _
lemma cost_pos (U : Pack S) : 0 ≤ p.cost U := p.tile_pos _

@[simp] lemma tile_one : p.tile 1 = 0 := by simp [tile]
lemma tile_mul (x y : Tile S) : p.tile (x*y) = p.tile x + p.tile y := by
  rw [tile,map_mul,p.times]; rfl
lemma tile_pow (x : Tile S) (n : ℕ) : p.tile (x^n) = n*p.tile x := by
  rw [tile,map_pow,p.power]; rfl
lemma cost_mul (U V : Pack S) : p.cost (U.pair V) = p.cost U + p.cost V := p.tile_mul (Tile.make U) (Tile.make V) 

lemma given (h : Gives A x) : p.tile x ≤ p A := by
  apply p.mono
  intro y hy
  rw [show y = x from Finset.mem_singleton.mp hy]
  exact h

lemma tile_mono (h : x ≤ y) : p.tile x ≤ p.tile y := p.given (gives_just.mpr h)
lemma takes (h : U.Takes V) : p.cost U ≤ p.cost V := p.tile_mono (Tile.make_le.mpr h)

end Tariff

end
end Ledger
