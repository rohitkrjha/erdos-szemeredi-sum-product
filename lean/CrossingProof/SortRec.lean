import CrossingProof.HalfBlocks

/- Chapter 8. §8.5. Define the ascending and descending recursions and show that every monotone observation, including each threshold, commutes with them. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

variable [LinearOrder α]

def choose (first : Bool) (a b : α) := if first then min a b else max a b
def pair (u : Bool) (x : Block (b+1) α) : Block b α :=
  fun i => choose u (x (left i)) (x (right i))

noncomputable def merge : (b : ℕ) → Bool → Block b α → Block b α
  | 0,_,x => x
  | b+1,u,x => join (merge b u (pair u x)) (merge b u (pair (!u) x))

noncomputable def sort : (b : ℕ) → Bool → Block b α → Block b α
  | 0,_,x => x
  | b+1,u,x => merge (b+1) u (join (sort b true (x ∘ left)) (sort b false (x ∘ right)))

lemma choose_comm (u : Bool) (a b : α) : choose u a b = choose u b a := by
  cases u <;> simp [choose,min_comm,max_comm]

section
variable [LinearOrder β] {f : α → β}
lemma observe_pair (m : Monotone f) (u : Bool) (x : Block (b+1) α) :
    f ∘ pair u x = pair u (f ∘ x) := by
  funext i
  cases u <;> simp [pair,choose,m.map_min,m.map_max]

lemma observe_merge (m : Monotone f) (u : Bool) (x : Block b α) :
    f ∘ merge b u x = merge b u (f ∘ x) := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [merge,map_join,ih,observe_pair m]

lemma observe_sort (m : Monotone f) (u : Bool) (x : Block b α) :
    f ∘ sort b u x = sort b u (f ∘ x) := by
  induction b generalizing u with
  | zero => rfl
  | succ b ih =>
    simp only [sort,observe_merge m,map_join,ih]
    rfl
end

section
variable [AddCommMonoid β] (f : α → β)
lemma pair_value (u : Bool) (x y : α) :
    f (choose u x y) + f (choose (!u) x y) = f x + f y := by
  rcases le_total x y with g|g
  · cases u <;> simp [choose,min_eq_left g,max_eq_right g,add_comm]
  · cases u <;> simp [choose,min_eq_right g,max_eq_left g,add_comm]
lemma merge_value (u : Bool) (x : Block b α) : ∑ j, f (merge b u x j) = ∑ j, f (x j) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [merge,sum_join,ih,ih,sum_halves f x,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => pair_value f _ _ _
lemma sort_value (u : Bool) (x : Block b α) : ∑ j, f (sort b u x j) = ∑ j, f (x j) := by
  induction b generalizing u with
  | zero => rfl
  | succ b ih =>
    rw [sort,merge_value,sum_join,ih,ih,sum_halves f x]
    rfl
end

end SumProductProof.Bitonic

end

