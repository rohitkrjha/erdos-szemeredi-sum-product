import BoardProbeLists
import BoardMarkedWords

/- Set the height threshold before the probe and list dimensions
are chosen. Its definition uses only the fixed parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
namespace WordSizes
noncomputable section
open Classical Ledger
open Real (log exp)

open ProbeLists MarkedWords

def size (X : Type) := log (Nat.card X)

lemma positive (X : Type) : 0 ≤ size X := Real.log_natCast_nonneg _

lemma upper (X : Type) [Nonempty X] [Finite X] : size X ≤ Nat.card X := by
  have h := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.card_pos (α:=X)))
  unfold size
  linarith

lemma pair (X Y : Type) [Nonempty X] [Nonempty Y] [Finite X] [Finite Y] :
    size (X × Y) = size X + size Y := by
  rw [size,Nat.card_prod,Nat.cast_mul]
  exact Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

lemma power (n : ℕ) (X : Type) [Finite X] : size (Fin n → X) = n * size X := by
  let := Fintype.ofFinite X
  simp only [size,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Real.log_pow]

lemma unif {D X : Type} [Fintype D] [Fintype X] [Nonempty D] [Nonempty X]
    {f : D → X} (h : UniformLists.Uniform f) : size X ≤ size D := by
  have hd := Fintype.card_pos (α:=D)
  simp only [size,Nat.card_eq_fintype_card]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_dvd hd (UniformLists.divides h))

variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {m j : ℕ}

def denom := 1 + size d.U + size d.W + log d.d
def overhead (b : Type) [Fintype b] (N n : ℕ) :=
  (N:ℝ) + Fintype.card b + 2 + 4*n

lemma den_lower : 1 ≤ denom d := by
  unfold denom
  linarith [positive d.U,positive d.W,Real.log_natCast_nonneg d.d]

lemma single (hN : 0 < N) :
    size (Cell d) ≤ overhead b N n * denom d := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have : NeZero d.d := ⟨d.dp.ne'⟩
  have hx := unif (uniformL d)
  have hy := unif (uniformR d)
  have hd : size (Column d) = n * log d.d := by
    rw [Column,power]
    simp [size]
  have hi : size (Fin N) ≤ (N:ℝ) := by simpa using upper (Fin N)
  have hb : size (Option b) ≤ (Fintype.card b:ℝ)+1 := by
    simpa [Nat.card_eq_fintype_card] using upper (Option b)
  simp only [Cell,ListArrays.Index,ListArrays.Tile,Tag,pair]
  have hh := den_lower d
  have h1 := mul_le_mul_of_nonneg_left hh
    (show (0:ℝ) ≤ N + (Fintype.card b:ℝ) + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_left
    (show log d.d ≤ denom d by unfold denom;linarith [positive d.U,positive d.W])
    (show (0:ℝ) ≤ 4 * n by positivity)
  unfold overhead denom at *
  linarith only [hx,hy,hd,hi,hb,h1,h2,Real.log_natCast_nonneg d.d]

def total (b : Type) [Fintype b] (N n m : ℕ) :=
  (m:ℝ) * (1 + overhead b N n)

lemma format (hN : 0 < N) (hj : 0 < j) (hm : j ≤ m) :
    size (Space (Cell d) j) ≤ total b N n m * denom d := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  have : NeZero d.d := ⟨d.dp.ne'⟩
  have hl : size (Fin j) ≤ (j:ℝ) := by simpa using upper (Fin j)
  rw [Space,pair,power]
  have hu : (j:ℝ) ≤ m := by exact_mod_cast hm
  have hx := (mul_le_mul_of_nonneg_right hu (positive (Cell d))).trans
    (mul_le_mul_of_nonneg_left (single d hN) (Nat.cast_nonneg m))
  unfold total
  linarith only [hl,hu,hx,mul_le_mul_of_nonneg_left (den_lower d) (Nat.cast_nonneg m)]

def threshold (b : Type) [Fintype b] (N n m : ℕ) (ζ : ℝ) :=
  max (Fintype.card b : ℝ) ((8 + 4*total b N n m)/ζ)

lemma high (hz : 0 < ζ) (i : Fin N) (hv : threshold b N n m ζ ≤ v) :
    (Fintype.card b:ℝ) ≤ d.H i ∧ 8 ≤ ζ*d.H i ∧
    ∀ j : ℕ, 0 < j → j ≤ m → (Fintype.card (Space (Cell d) j):ℝ) ≤ exp (ζ*d.H i/4) := by
  have hN := i.isLt
  have hn : 0 < N := (Nat.zero_le i.val).trans_lt hN
  have ht : 0 ≤ total b N n m := by unfold total overhead;positivity
  have h := d.tall i
  change v*(1+log (Fintype.card d.U)+log (Fintype.card d.W)+log d.d) ≤ d.H i at h
  have hs : v*denom d ≤ d.H i := by simpa only [denom,size,Nat.card_eq_fintype_card] using h
  have hd := den_lower d
  have hv' := max_le_iff.mp hv
  have hp := (div_le_iff₀ hz).mp hv'.2
  have hy : 0 ≤ v := (Nat.cast_nonneg _).trans hv'.1
  have hb : (Fintype.card b:ℝ) ≤ d.H i :=
    hv'.1.trans ((le_mul_of_one_le_right hy hd).trans hs)
  have hu : (8+4*total b N n m) * denom d ≤ ζ*d.H i :=
    le_trans (mul_le_mul_of_nonneg_right hp (zero_le_one.trans hd))
      (by linarith only [mul_le_mul_of_nonneg_left hs hz.le])
  refine ⟨hb,by linarith [mul_nonneg ht (show 0 ≤ denom d by linarith)],?_⟩
  intro j hj hm
  have : NeZero j := ⟨hj.ne'⟩
  have : NeZero N := ⟨hn.ne'⟩
  have : NeZero d.d := ⟨d.dp.ne'⟩
  apply (Real.log_le_iff_le_exp (by positivity)).mp
  have hf := format d hn hj hm
  rw [size,Nat.card_eq_fintype_card] at hf
  linarith only [hf,hd,hu]

end
end WordSizes
