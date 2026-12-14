import CrossingProof.SignedRows

/- Chapter 8. §8.5. Treat a repeated row as several occurrences. The padding contributes a zero to additive totals and a unit to multiplicative weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1160000
noncomputable section
open Classical
namespace SumProductProof.Slots

variable {I J α β : Type*} [Fintype I]

def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})

lemma mem_contents {v : I → Option α} {a : α} :
    a ∈ contents v ↔ ∃ i, v i = some a := by
  simp only [contents,Multiset.mem_sum,Finset.mem_univ,true_and]
  exact exists_congr fun i => by cases v i <;> simp [eq_comm]

lemma permute [Fintype J] (e : J ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v :=
  e.sum_comp (fun i => (v i).elim (0 : Multiset α) (fun a => {a}))

def total [AddCommMonoid β] (f : α → β) : Multiset α →+ β where
  toFun m := (m.map f).sum
  map_zero' := by simp
  map_add' m n := by simp

@[simp] lemma total_apply [AddCommMonoid β] (f : α → β) (m : Multiset α) :
    total f m = (m.map f).sum := rfl

lemma sum_contents [AddCommMonoid β] (f : α → β) (v : I → Option α) :
    ((contents v).map f).sum = ∑ i, (v i).elim 0 f := by
  change total f _ = _
  rw [contents,map_sum]
  exact Finset.sum_congr rfl fun i _ => by cases v i <;> simp

lemma prod_contents [CommMonoid β] (f : α → β) (v : I → Option α) :
    ((contents v).map f).prod = ∏ i, (v i).elim 1 f :=
  sum_contents (β:=Additive β) f v

lemma card_contents (v : I → Option α) : (contents v).card = ∑ i, (v i).elim 0 (fun _ => 1) := by
  rw [contents,Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => by cases v i <;> simp

lemma card_le (v : I → Option α) : (contents v).card ≤ Fintype.card I := by
  rw [card_contents]
  refine (Finset.sum_le_sum (g:=fun _ => 1) ?_).trans (by simp)
  intro i _
  cases v i <;> simp

lemma same_totals [AddCommGroup β] (f : Option α → β) {u v : I → Option α}
    (h : contents u = contents v) : ∑ i, f (u i) = ∑ i, f (v i) := by
  let g (a : α) := f (some a) - f none
  have aux (w : I → Option α) :
      ∑ i, f (w i) - ∑ _ : I, f none = ((contents w).map g).sum := by
    rw [sum_contents,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases w i <;> simp [g]
  exact sub_left_inj.mp ((aux u).trans (by rw [h,aux]))

end SumProductProof.Slots

end

