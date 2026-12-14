import SliceBranch
import TraceWords

/- Chapter 7. Data for one repeated letter, with its original map and its total length. All crude estimates are fixed before selecting the algebra or approximating the map. -/
set_option autoImplicit false
set_option maxHeartbeats 1930000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] {f : X → ℤ} {V : Pack S} {K B δ : ℝ} {m : ℕ}

structure Block (g : Stretch i) (C : Menu S) (w n l : ℕ) (K : ℝ) (P : Board R X)
    (f : X → ℤ) (V : Pack S) where
  L : Slice g C w n P f
  D : Finset R
  v : R → X × V.X → ℤ
  c : ℝ
  A : ℝ
  cover : Covers P D
  loc : ∀ s, (P.prod (V.B.map i)).At s (v s)
  pos : 0 < l
  len : l ≤ n
  even : ∀ x, (2:ℤ)^(w*n) ∣ f x
  cBound : |c| ≤ exp (K*n)
  eq : ∀ y, (V.x y:ℝ) = c * act f (fun z => (intMap v D z:ℝ)) y
  nn : 0 ≤ A
  loss : A*l + A*l + rate D A*l ≤ K*n
  dim : (Fintype.card X:ℝ) ≤ exp (A*l)
  norm : Arch f (A*l)
  kernel : ∀ s ∈ D, ∀ x, |(v s x:ℝ)| ≤ exp (A*l)

namespace Block

variable (M : Block g C w n l K P f V)

def raw (M : Block g C w n l K P f V) (z : X × V.X) : ℝ := (intMap M.v M.D z:ℝ)

include M in
lemma positive : 0 < n := M.pos.trans_le M.len
lemma raw_size (z) : |M.raw z| ≤ exp (rate M.D M.A*l) := map_bound M.kernel z

lemma exact_size (y) : |act f M.raw y| ≤ exp (K*n) :=
  (act_bound M.norm M.dim M.raw_size y).trans (Real.exp_le_exp.mpr M.loss)

lemma crude [Fintype V.X] (hw : 0 < w) :
    M.L.Est M.raw (saving w n + K*n - 1) :=
  M.L.crude hw M.positive M.dim M.raw_size
    (by linarith only [M.loss,mul_nonneg M.nn (Nat.cast_nonneg (α:=ℝ) l)])

end Block

end Ledger.Lift

end

