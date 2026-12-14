import Separate

/- Logarithmic accounting for separated sums, including zeros. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace SeparationCost
noncomputable section
open Classical Finset Separate
open Real (exp log)

variable {X Y U V I K : Type} [Field K] {A : X → Y → K} {a b : ℝ}

def Bound (a : ℝ) (A : X → Y → K) := ∃ r : ℕ, (r:ℝ) ≤ exp a ∧ SumOf r A

lemma Bound.mono (h : Bound a A) (ha : a ≤ b) : Bound b A := by
  obtain ⟨r,hr,h⟩ := h
  exact ⟨r,hr.trans (Real.exp_le_exp.mpr ha),h⟩

lemma Bound.pull (h : Bound a A) (x : U → X) (y : V → Y) :
    Bound a (fun i j => A (x i) (y j)) := by
  obtain ⟨r,hr,h⟩ := h
  exact ⟨r,hr,h.pull ..⟩

lemma card_exp (I : Type) [Fintype I] : (Fintype.card I:ℝ) ≤ exp (log (Fintype.card I)) := by
  rcases isEmpty_or_nonempty I with h|h
  · simp
  exact (Real.exp_log (Nat.cast_pos.mpr (Fintype.card_pos (α:=I)))).symm.le

lemma Bound.fore [Fintype X] (A : X → Y → K) :
    Bound (log (Fintype.card X)) A :=
  ⟨_,card_exp _,from_rows _⟩

lemma Bound.rear [Fintype Y] (A : X → Y → K) :
    Bound (log (Fintype.card Y)) A :=
  ⟨_,card_exp _,from_columns _⟩

lemma Bound.zero (a : ℝ) : Bound a (0 : X → Y → K) :=
  ⟨0,by rw [Nat.cast_zero];exact (Real.exp_pos _).le,Empty,inferInstance,by simp,0,0,by simp⟩

lemma rank [Fintype Y] (M : Matrix X Y K) (ha : (M.rank:ℝ) ≤ exp a) :
    Bound a (fun i j => M i j) :=
  ⟨_,ha,of_matrix M⟩

variable [Fintype I] {F : I → X → Y → K} {c : I → ℝ}

lemma product (h : ∀ i, Bound (c i) (F i)) :
    Bound (∑ i, c i) (fun x y => ∏ i, F i x y) := by
  choose n hn hs using h
  refine ⟨_,?_,combine hs⟩
  rw [Nat.cast_prod,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => hn i

lemma total (h : ∀ i, Bound a (F i)) :
    Bound (log (Fintype.card I)+a) (fun x y => ∑ i, F i x y) := by
  choose n hn hs using h
  refine ⟨_,?_,Separate.total hs⟩
  rw [Nat.cast_sum,Real.exp_add]
  refine (sum_le_sum (g:=fun _ => exp a) fun i _ => hn i).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_exp I) (Real.exp_pos _).le

lemma stack (h : ∀ i, Bound a (F i)) :
    Bound (log (Fintype.card I)+a) (fun x (y : I × Y) => F y.1 x y.2) := by
  choose n hn hs using h
  refine ⟨_,?_,Separate.stack hs⟩
  rw [Nat.cast_sum,Real.exp_add]
  refine (sum_le_sum (g:=fun _ => exp a) fun i _ => hn i).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_exp I) (Real.exp_pos _).le

end
end SeparationCost
