import CrossingProof.SlotOrder

/- Chapter 8. §8.5. The two halves of a block and the two directions of a compare-exchange. Use sums with arbitrary test weights to track multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

lemma twice (b : ℕ) : 2^(b+1) = 2 * 2^b := by rw [pow_succ,mul_comm]

def left (i : Pos b) : Pos (b+1) := ⟨i.val,by rw [twice]; omega⟩
def right (i : Pos b) : Pos (b+1) := ⟨i.val+2^b,by rw [twice]; omega⟩

def join (x y : Block b α) : Block (b+1) α := fun j =>
  if h : j.val < 2^b then x ⟨j,h⟩ else y ⟨j.val-2^b,by have := j.isLt; have := twice b; omega⟩

@[simp] lemma join_left (x y : Block b α) (i : Pos b) : join x y (left i) = x i := by
  simp [join,left,i.isLt]
@[simp] lemma join_right (x y : Block b α) (i : Pos b) : join x y (right i) = y i := by
  simp [join,right]
@[simp] lemma join_first (x y : Block b α) : join x y ∘ left = x := funext (join_left x y)
@[simp] lemma join_second (x y : Block b α) : join x y ∘ right = y := funext (join_right x y)

lemma position (j : Pos (b+1)) : (∃ i, left i = j) ∨ (∃ i, right i = j) := by
  have := j.isLt
  have := twice b
  by_cases e : j.val < 2^b
  · exact .inl ⟨⟨j,e⟩,rfl⟩
  · exact .inr ⟨⟨j.val-2^b,by omega⟩,Fin.ext (Nat.sub_add_cancel (le_of_not_gt e))⟩

lemma halves {x y : Block (b+1) α} (l : x ∘ left = y ∘ left) (r : x ∘ right = y ∘ right) :
    x = y := by
  funext j
  rcases position j with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact congrFun l i
  · exact congrFun r i

@[simp] lemma recover (x : Block (b+1) α) : join (x ∘ left) (x ∘ right) = x :=
  halves (join_first ..) (join_second ..)

lemma map_join (f : α → β) (x y : Block b α) : f ∘ join x y = join (f ∘ x) (f ∘ y) := by
  funext i
  rcases position i with ⟨j,rfl⟩|⟨j,rfl⟩ <;> simp

def splitEquiv (b : ℕ) : Pos b ⊕ Pos b ≃ Pos (b+1) :=
  Equiv.ofBijective (Sum.elim left right) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    refine ⟨?_,by simp [Pos,twice,two_mul]⟩
    intro j
    rcases position j with ⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr i,rfl⟩)

lemma sum_halves [AddCommMonoid β] (f : α → β) (x : Block (b+1) α) :
    ∑ i, f (x i) = ∑ i, f (x (left i)) + ∑ i, f (x (right i)) := by
  rw [← (splitEquiv b).sum_comp (fun i => f (x i)),Fintype.sum_sum_type]
  rfl

lemma sum_join [AddCommMonoid β] (f : α → β) (x y : Block b α) :
    ∑ i, f (join x y i) = ∑ i, f (x i) + ∑ i, f (y i) := by
  rw [sum_halves]
  simp only [join_left,join_right]

end SumProductProof.Bitonic

end

