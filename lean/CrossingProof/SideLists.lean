import CrossingProof.JoinLists
import CrossingProof.OutputTags

/- Chapter 8. §8.7. Concatenate two destination alphabets with disjoint tags. The sum of all postings on each summand is unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

namespace Emit
lemma left {f : X → C → ℤ} (a : Emit s x c n f) :
    Emit s x (c.sum d) n (fun r => Sum.elim (f r) (0 : D → ℤ)) := by
  obtain ⟨u,hu⟩ := a
  refine ⟨⟨u.I,u.count,fun i r => (u.dest i r).map Sum.inl,u.value,
    fun i => left_tag (u.access i),u.digits,u.bound⟩,?_⟩
  intro r
  funext j
  cases j <;> simp [Channels.net,give_left,hu,Finset.sum_apply]

lemma right {g : X → D → ℤ} (a : Emit s x d n g) :
    Emit s x (c.sum d) n (fun r => Sum.elim (0 : C → ℤ) (g r)) := by
  obtain ⟨u,hu⟩ := a
  refine ⟨⟨u.I,u.count,fun i r => (u.dest i r).map Sum.inr,u.value,
    fun i => right_tag (u.access i),u.digits,u.bound⟩,?_⟩
  intro r
  funext j
  cases j <;> simp [Channels.net,give_right,hu,Finset.sum_apply]

lemma combine {f : X → C → ℤ} {g : X → D → ℤ} (a : Emit s x c n f) (b : Emit s x d m g) :
    Emit s x (c.sum d) (max n m+1) (fun r => Sum.elim (f r) (g r)) := by
  have e : (fun r => Sum.elim (f r) (g r)) =
      (fun r => (Sum.elim (f r) (0 : D → ℤ)) + (Sum.elim (0 : C → ℤ) (g r))) := by
    funext r j
    cases j <;> simp
  rw [e]
  exact a.left.add b.right
end Emit

end SumProductProof.Second

end

