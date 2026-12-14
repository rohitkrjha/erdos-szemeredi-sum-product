import CrossingProof.PageBits

/- Chapter 8. §8.7. The header and packet messages of one summary are exactly the terminal-bit table, with multiplicity one. A sum over active keys gives the full table. -/
set_option autoImplicit false
set_option maxHeartbeats 1710000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

lemma split_tab {α β X : Type} [Finite α] [Finite β] (f : α ⊕ β → X) :
    tab f = tab (fun i => f (.inl i)) + tab (fun i => f (.inr i)) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [tab_eq_sum,Fintype.sum_sum_type,tab_eq_sum,tab_eq_sum]

lemma word_message (k : B.A.Key) (j : B.Job) :
    B.allBits k j = tab (B.headBit (B.mark k j)) +
      ∑ t, tab (B.lineBit (B.line k j t)) := by
  unfold allBits
  erw [← tab_reindex (B.fieldCode j.1).pos (fun i => B.say (k,j.1) i (B.wordAt (B.field k j) i))]
  let f := B.field k j
  let say (a : (B.fieldCode j.1).idx) :=
    B.say (k,j.1) ((B.fieldCode j.1).pos a) ((B.fieldCode j.1).val f a)
  simp only [wordAt,Equiv.symm_apply_apply]
  change tab say = _
  let u : B.headCode.idx ⊕ (Σ _ : Fin j.1.val, B.blockCode.idx) → B.Message := fun a => say a
  refine (split_tab u).trans ?_
  rw [tab_sigma (fun a => u (.inr a)),sum_tab]
  rfl

namespace Profile
variable {B} (p : B.Profile)

lemma wants_eq : B.wants p.headers p.lines = ∑ i, B.allBits (p.key i) (p.item i) := by
  rw [wants,headers,lines,map_sum]
  simp only [Slots.total_apply,map_tab,sum_tab,word_message,Finset.sum_add_distrib]
end Profile

end SumProductProof.Second.Book

end

