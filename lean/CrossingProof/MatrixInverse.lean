import CrossingProof.DisplayMatrix

/- Chapter 8. §8.6. Any compatible family is the unique computation on a valid encoded input. The constant rows are forced even if no gate reads them. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

open CircuitBook
variable {α : Type} {b m q : ℕ}
variable {c : Codec α} {lab : α → Fin b → Bool} {wt : α → ℤ}
    (d : Display c lab wt (m+1) q)

lemma Display.recover (u : Link c.idx (m+1) → Bool) (v : Fin (m+1) → Cable q)
    (h : ∀ i j, d.cell i j (u i) (v j)) :
    ∃ a, d.line a = u ∧ d.column a = v := by
  let x (i : c.idx) := u (.inl i)
  let z (j : Fin (m+1)) := u (.inr (.inl j))
  have get (j t) : u (d.query j t) = v j t := (h _ j).2.1 t rfl
  have eql : u = fetch x z := by
    funext i
    rcases i with i | (j|y)
    · rfl
    · rfl
    · exact (h _ 0).1 y rfl
  have tr : d.path x = z := by
    apply (d.unique x z).mp
    intro j
    rw [← eql]
    have r : (fun i => u (d.book.pred j i)) = fun i => v j (.inl i) :=
      funext fun i => get j (.inl i)
    rw [r,(h (.inr (.inl j)) j).2.2.2]
    exact (get j answer).symm
  have val : x ∈ Set.range c.val := by
    apply (d.valid x).mp
    rw [tr,← eql]
    exact (get 0 cert).trans (h (.inr (.inl 0)) 0).2.2.1
  obtain ⟨a,ha⟩ := val
  have r : d.line a = u := by rw [Display.line,ha,tr,← eql]
  refine ⟨a,r,funext fun j => funext fun t => ?_⟩
  rw [Display.column,Function.comp_apply,r,get]

end SumProductProof.First

end

