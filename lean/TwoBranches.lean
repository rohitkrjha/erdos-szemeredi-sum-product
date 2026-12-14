import TraceBlock

/- Chapter 7. Keep the lift and its correction as two exact terms. They need separate size estimates but use a shared finite alphabet and coefficient bound. -/
set_option autoImplicit false
set_option maxHeartbeats 1930000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] {f : X → ℤ} {V : Pack S} {K B δ : ℝ} {m : ℕ}

lemma Block.pair (M : Block g C w n l K P f V)
    (hr : 2 ≤ exp r) (F G : Fin (d+1) → V.X → ℝ)
    (e : ∀ y, act f M.raw y = F 0 y + G 0 y)
    (h : ∃ H, Rated H C (tax g) ∧ ∃ b, Branch H w g.γ K B n V.B 0 F b r 0)
    (k : ∃ H, Rated H C (tax g) ∧ ∃ b, Branch H w g.γ K B n V.B n G b r 0) :
    ∃ H, Rated H C (tax g) ∧ ∃ b,
      Model H d w g.γ K B n (Tile.make V) b r 0 := by
  obtain ⟨H,p,b,t⟩ := h
  obtain ⟨I,q,c,u⟩ := k
  have v : Rated (H ∪ I) C (tax g) :=
    fun j hj => (Finset.mem_union.mp hj).elim (p j) (q j)
  refine ⟨H ∪ I,v,max b c,V,rfl,M.c,M.cBound,Bool,inferInstance,
    fun j => if j then 0 else n,fun j => if j then F else G,
    ?_,?_,fun y => ?_⟩
  · simpa [Terms] using hr
  · rintro (_|_)
    · exact u.enlarge Finset.subset_union_right (le_max_right ..) le_rfl le_rfl
    exact t.enlarge Finset.subset_union_left (le_max_left ..) le_rfl le_rfl
  rw [M.eq]
  change M.c * act f M.raw y = _
  rw [e]
  simp

end Ledger.Lift

end

