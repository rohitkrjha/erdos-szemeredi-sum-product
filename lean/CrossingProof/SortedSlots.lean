import CrossingProof.PaddedSlots

/- Chapter 8. §8.5. Every capped multiset can be placed in order. Counting the entries above a cut proves uniqueness without imposing any chosen permutations on equal symbols. -/
set_option autoImplicit false
set_option maxHeartbeats 1160000
noncomputable section
open Classical
namespace SumProductProof.Slots

variable {I J α β : Type*} [Fintype I]

variable [LinearOrder I] [LinearOrder β]

lemma at_cut {a b : I → β} (ha : Monotone a) (hb : Monotone b)
    (e : ∀ f : β → ℤ, ∑ i, f (a i) = ∑ i, f (b i)) (i : I) : b i ≤ a i := by
  by_contra! h
  let f (x : β) : ℤ := if a i < x then 1 else 0
  have u (j) : f (a j) ≤ f (b j) := by
    by_cases t : a i < a j
    · have r := h.trans_le (hb (ha.reflect_lt t).le)
      simp only [f,ite_eq_left t,ite_eq_left r,le_refl]
    · simp only [f,ite_eq_right t]
      split <;> decide
  have g : ∑ j, f (a j) < ∑ j, f (b j) :=
    Finset.sum_lt_sum (fun j _ => u j) ⟨i,Finset.mem_univ i,by simp [f,h]⟩
  exact g.ne (e f)

lemma unique {m : Option α → β} (hm : Function.Injective m) {u v : I → Option α}
    (a : Monotone (m ∘ u)) (b : Monotone (m ∘ v)) (e : contents u = contents v) : u = v := by
  have h (f : β → ℤ) := same_totals (f ∘ m) e
  exact funext fun i => hm (le_antisymm (at_cut b a (fun f => (h f).symm) i) (at_cut a b h i))

lemma fill (m : Multiset α) (n : ℕ) (h : m.card ≤ n) :
    ∃ v : Fin n → Option α, contents v = m := by
  induction m using Multiset.induction_on generalizing n with
  | empty => exact ⟨fun _ => none,by simp [contents]⟩
  | cons a m ih =>
    rw [Multiset.card_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,e⟩ := ih n (Nat.le_of_succ_le_succ h)
      refine ⟨Fin.cons (some a) v,?_⟩
      rw [← e]
      simp [contents,Fin.sum_univ_succ]

lemma exists_sorted (key : Option α → β) (m : Multiset α) (h : m.card ≤ Fintype.card I) :
    ∃ v : I → Option α, Monotone (key ∘ v) ∧ contents v = m := by
  obtain ⟨v,e⟩ := fill m _ h
  let p := Tuple.sort (key ∘ v)
  let j := (Fintype.orderIsoFinOfCardEq I rfl).symm
  refine ⟨(v ∘ p) ∘ j.toEquiv, (Tuple.monotone_sort (key ∘ v)).comp j.monotone,?_⟩
  rw [permute,permute,e]

end SumProductProof.Slots

end

