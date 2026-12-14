import PacketCosts

/- Expansion at an input column list and an output row list. The
decoder is blind to the label except through the matrix it receives. -/
set_option autoImplicit false
set_option maxHeartbeats 890000
namespace GoodTerms
noncomputable section
open Classical Finset PacketCosts HybridWords DecodingMatrices
open scoped Kronecker

variable {I J D U W X Y L : Type} [Fintype J] [DecidableEq J]
    [Fintype D] [Fintype U] [DecidableEq W] {p r v k l a : ℕ}
    [Fact p.Prime] {β : ℝ}
    {S : I → L → Matrix U W ℤ} {q : L} {A : I → J → Matrix D D ℤ}
    {x : D → X} {y : D → Y}
    (w : PacketWitness.Witness I J L X Y p S q A x y a k l r v β)
variable (i : I) (u z : J → D)

/-- Scalar multiplying all of the words for this row and column. -/
def scalar (A : I → J → Matrix D D ℤ) (i : I) (u z : J → D) :=
  ∏ j, A i j (z j) (u j)

def slice (s : Finset J) (j : J) : Matrix w.V w.B (ZMod p) :=
  if j ∈ s then w.F (x (u j)) - w.G i j (y (z j)) else w.G i j (y (z j))

def block (s : Finset J) : Matrix (J → w.V) (J → w.B) (ZMod p) :=
  (scalar A i u z:ZMod p) • together (slice w i u z s)

def raw : Matrix (J → w.V) (J → w.B) (ZMod p) :=
  (scalar A i u z:ZMod p) • together (fun j => w.F (x (u j)))

def remainder : Matrix (J → w.V) (J → w.B) (ZMod p) :=
  Matrix.of fun e b => errors w (SymbolCost.pair u b) (i,SymbolCost.pair z e)

lemma raw_sum : raw w i u z = ∑ s, block w i u z s := by
  unfold raw block
  rw [← Finset.smul_sum]
  congr 1
  ext a b
  rw [Matrix.sum_apply]
  let R (j : J) := w.G i j (y (z j)) (a j) (b j)
  let F (j : J) := w.F (x (u j)) (a j) (b j)
  have h := expand (fun j => F j - R j) R
  simp only [sub_add_cancel] at h
  refine h.trans (sum_congr rfl fun s _ => ?_)
  exact prod_congr rfl fun j _ => by by_cases hj : j ∈ s <;> simp [slice,hj,F,R]

lemma remainder_sum : remainder w i u z =
    ∑ s : Finset J, if β * Fintype.card J < (s.card:ℝ) then block w i u z s else 0 := by
  ext e b
  rw [Matrix.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : β * Fintype.card J < (s.card:ℝ)
  · simp only [ite_eq_left hs,block,Matrix.smul_apply,smul_eq_mul,scalar,
      Int.cast_prod,together,Matrix.of_apply,← prod_mul_distrib]
    exact prod_congr rfl fun j _ => by
      by_cases hj : j ∈ s <;> simp [diff,bottom,hj,slice,SymbolCost.pair,Matrix.sub_apply]
  · simp [hs]

lemma kept : raw w i u z - remainder w i u z =
    ∑ s : Finset J, if (s.card:ℝ) ≤ β * Fintype.card J then block w i u z s else 0 := by
  rw [raw_sum,remainder_sum,← sum_sub_distrib]
  exact sum_congr rfl fun s _ => by
    rcases le_or_gt (s.card:ℝ) (β * Fintype.card J) with h|h
    · simp [h,not_lt.mpr h]
    · simp [h,not_le.mpr h]

end
end GoodTerms
