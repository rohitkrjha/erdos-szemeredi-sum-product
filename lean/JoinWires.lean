import WireRoots

/- A contraction of two adjacent wires loses no multiplicity. The
intermediate index is summed at the common endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S J X Y Z W : Type} [Finite J] [Finite X] [Finite Y] [Finite Z] [Finite W]

lemma splice (s t r : S) (J : Type) [Finite J] :
    ((Board.wire s t J).prod (Board.wire t r J)).Res
      (tmul (wire J ℤ) (wire J ℤ)) (Board.wire s r J) (wire J ℤ) := by
  let _ := Fintype.ofFinite J
  let f : (J × J) × J → (J × J) × J × J := fun a => ((a.1.1,a.2),(a.2,a.1.2))
  have h : ((Board.wire s r J).prod (Board.atom t J)).Local
      ((Board.wire s t J).prod (Board.wire t r J)) f :=
    fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,e.2,e.1.2⟩
  convert Board.res_pull_contract (tmul (wire J ℤ) (wire J ℤ)) h (Board.pure_const _ 1) using 1
  ext a
  simp [wire,f,mul_ite]

lemma rearrange (B : Board S X) (C : Board S Y) (D : Board S Z) (E : Board S W)
    (x : X → ℤ) (y : Y → ℤ) (z : Z → ℤ) (w : W → ℤ) :
    ((B.prod C).prod (D.prod E)).Res (tmul (tmul x y) (tmul z w))
      ((B.prod D).prod (C.prod E)) (tmul (tmul x z) (tmul y w)) :=
  Board.takeAlong (f:=fun a => ((a.1.1,a.2.1),a.1.2,a.2.2))
    (fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩) (fun _ => mul_mul_mul_comm ..)


end
end Ledger
