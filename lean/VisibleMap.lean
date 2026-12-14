import IntegerFactors
import RationalTables

/- Chapter 7. Read a rational restriction as the contraction of a product of integer maps, up to one real scalar. Include all input sites in the support even if their factor is constant. -/
set_option autoImplicit false
set_option maxHeartbeats 1780000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

lemma visible_map (U : Pack R) (V : Pack S) [Fintype U.X] (h : (V.send i).Takes U) :
    ∃ (D : Finset R) (v : R → U.X × V.X → ℤ) (c : ℝ),
    Covers U.B D ∧ (∀ s, (U.B.prod (V.B.map i)).At s (v s)) ∧
    ∀ y, (V.x y:ℝ) = c * act U.x (fun z => (intMap v D z:ℝ)) y := by
  have t : U.B.Res U.rat (V.B.map i) V.rat := h
  obtain ⟨f,hf,he⟩ := (Board.res_iff ..).mp t
  obtain ⟨A,hA⟩ := U.B.bounded
  obtain ⟨B,hB⟩ := (V.B.map i).bounded
  let D := A ∪ B
  have p : Covers U.B D := fun _ g => hA _ (mt (Finset.mem_union_left B) g)
  have q : Covers (U.B.prod (V.B.map i)) D := fun s g _ _ =>
    ⟨p s g _ _,hB s (mt (Finset.mem_union_right A) g) _ _⟩
  obtain ⟨c,v,l,e⟩ := integer_factors hf D q
  refine ⟨D,v,(c:ℝ),p,l,fun y => ?_⟩
  have a := congrArg (Rat.cast : ℚ → ℝ) (he y)
  simp only [Pack.rat,Function.comp_apply,e,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] at a
  rw [a,act,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Ledger.Lift

end

