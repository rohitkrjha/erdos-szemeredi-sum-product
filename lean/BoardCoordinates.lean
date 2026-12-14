import PreservedMidpoint

/- Represent any nonzero finite board using one full coordinate per active site. The retraction works for every placement. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)


variable {S R X I : Type} [Finite I] {τ : Tariff S}
    {u : I → R} {W : Pack R}

lemma board_coordinates [Nonempty I] (h : W.B.supp ⊆ Set.range u) :
    ∃ (write : W.X → I → W.X) (read : (I → W.X) → W.X),
      (∀ x, read (write x) = x) ∧
      ∀ f : R → S, (W.B.map f).Local (Board.shared (f ∘ u) W.X) write ∧
        (Board.shared (f ∘ u) W.X).Local (W.B.map f) read := by
  let a := Classical.arbitrary W.X
  let j := Function.invFun u
  let write := fun x i => W.B.replace (u i) a x
  let read := fun w : I → W.X => (W.B.choose a (w ∘ j)).choose
  have hp (w : I → W.X) (s : R) : W.B.rel s (read w) (w (j s)) :=
    (W.B.choose a (w ∘ j)).choose_spec s
  have k {s : R} (e : s ∈ W.B.supp) : u (j s) = s := Function.invFun_eq (h e)
  refine ⟨write,read,fun x => ?_,fun f => ⟨?_,?_⟩⟩
  · apply W.B.detect
    intro s
    by_cases e : s ∈ W.B.supp
    · apply W.B.trans (hp _ s)
      dsimp only [write]
      rw [k e]
      exact W.B.part ..
    exact W.B.outside e _ _
  · intro s x y hx i hi
    exact W.B.get_eq (u i) a x y (hx _ hi.symm)
  intro s x y hx r hr
  by_cases e : r ∈ W.B.supp
  · have g := hx (j r) (by rw [Function.comp_apply,k e,hr])
    apply W.B.trans (hp _ r)
    rw [g]
    exact W.B.symm (hp ..)
  exact W.B.outside e _ _

lemma Tariff.express [Nonempty I] (h : W.B.supp ⊆ Set.range u) :
    ∃ v : (I → W.X) → ℤ, v ≠ 0 ∧ ∀ (q : Tariff S) (f : R → S),
      q.book.val (Board.shared (f ∘ u) W.X) v = ↑((q.pull f).cost W) := by
  obtain ⟨i,j,w,t⟩ := board_coordinates (S:=S) h
  refine ⟨W.x ∘ j,fun e => W.live (funext fun x => ?_),fun q f => ?_⟩
  · simpa only [Function.comp_apply,w,Pi.zero_apply] using congrFun e (i x)
  have e : q.book.val (W.B.map f) W.x = ↑((q.pull f).cost W) := q.known (W.send f)
  rw [← e]
  exact le_antisymm (q.book.val_le_of_pull (t f).2 (fun _ => rfl))
    (q.book.val_le_of_pull (t f).1 (fun x => by simp [w]))

end
end Ledger
