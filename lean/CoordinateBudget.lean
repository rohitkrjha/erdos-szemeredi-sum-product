import ExtraSupply

/- Chapter 7. Count output coordinates of a word by multiplying the dimensions of its letters. Raising a dictionary multiplies its logarithmic size by the same factor. -/
set_option autoImplicit false
set_option maxHeartbeats 120000
noncomputable section
open Classical
namespace Ledger
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R : Type} {i : S → R} {g : Stretch i}
    {A B : Menu R} {C D : Menu S} {a b : ℝ} {n m : ℕ}

open Dyad

def dim (x : Tile S) := Nat.card x.read.X

lemma dim_make (U : Pack S) : dim (Tile.make U) = Nat.card U.X := by
  obtain ⟨e,_,_⟩ := Tile.make_eq.mp (Tile.make_read (Tile.make U))
  exact Nat.card_congr e

lemma dim_mul (x y : Tile S) : dim (x*y) = dim x * dim y := by
  rw [← Tile.make_read x,← Tile.make_read y,← Tile.make_pair,dim_make,dim_make,dim_make]
  exact Nat.card_prod _ _

lemma dim_one : dim (1 : Tile S) = 1 := by
  rw [← Tile.make_idle,dim_make]
  exact show Nat.card Unit = 1 by simp

lemma dim_pow (x : Tile S) (k : ℕ) : dim (x^k) = dim x ^ k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,dim_one]
  | succ k ih => rw [pow_succ,pow_succ,dim_mul,ih]

def FitsWord (D : Finset (ℕ × Tile S)) (k : ℕ) :=
  ∀ d ∈ D, (dim d.2 : ℝ) ≤ box (k*d.1)

variable {J : Finset (ℕ × Tile S)} {k : ℕ}

lemma Valid.dim_bound (h : Valid J C) : ∃ k, FitsWord J k := by
  let cost : ℕ × Tile S → ℕ := fun d => dim d.2
  obtain ⟨r,hr⟩ := Dyad.unbounded ((J.sup cost : ℕ):ℝ)
  refine ⟨r,?_⟩
  intro d hd
  have H : cost d ≤ J.sup cost := Finset.le_sup hd
  have K : 0 < d.1 := (h d hd).1
  have P : (cost d:ℝ) ≤ box r := (Nat.cast_le.mpr H).trans hr
  exact P.trans (Dyad.mono (Nat.le_mul_of_pos_right r K))

lemma FitsWord.raise (h : FitsWord J k) (m : ℕ) : FitsWord (raised J m) (k*m) := by
  rintro _ hd
  obtain ⟨⟨a,x⟩,hx,rfl⟩ := Finset.mem_image.mp hd
  change (dim (x^m):ℝ) ≤ box (k*m*a)
  rw [dim_pow,Nat.cast_pow,Nat.mul_right_comm,Dyad.mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (h _ hx) _

lemma FitsWord.word (h : FitsWord J k) {x : Tile S} (v : Word J n x) :
    (dim x:ℝ) ≤ box (k*n) := by
  induction v with
  | nil => simp [dim_one]
  | @step m j x y _ l ih =>
    rw [dim_mul,Nat.cast_mul,Nat.mul_add,Dyad.add]
    have p : (dim y:ℝ) ≤ box (k*j) := h (j,y) l
    exact mul_le_mul ih p (Nat.cast_nonneg (dim y)) (Dyad.pos (k*m)).le

end Ledger

end

