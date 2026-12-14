import DiagonalPowers
import LabelRestriction

/- Comparison of diagonals and a coordinate bound for arbitrary tiles. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y J L I K : Type} {B : Board S X} {C : Board S Y}
    {u : J → S}

variable [Finite J] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

omit [Finite J] in
lemma shared_decomp [Fintype L] [Nonempty J] [CommSemiring K] :
    shared J L K = ∑ l : L, fun w => if w = (fun _ => l) then 1 else 0 := by
  ext w
  rw [Finset.sum_apply]
  let i := Classical.arbitrary J
  unfold shared
  split
  next h =>
    have hw : w = fun _ => w i := funext fun j => h j i
    conv_rhs => rw [hw]
    have e (l : L) : (fun _ : J => w i) = (fun _ => l) ↔ w i = l :=
      ⟨fun h => congrFun h i,fun h => by rw [h]⟩
    simp [e]
  next h =>
    symm
    apply Finset.sum_eq_zero
    intro l _
    have hne : w ≠ fun _ => l := fun he => h (by rw [he];simp)
    simp [hne]

instance Pack.inhabitedX (U : Pack S) : Nonempty U.X := by
  obtain ⟨x,_⟩ := Function.ne_iff.mp U.live
  exact ⟨x⟩

namespace Tile
lemma diag_sites [Nonempty J] [Finite I] [Nonempty I] {v : I → S}
    (h : Set.range u ⊆ Set.range v) (X : Type) [Finite X] [Nonempty X] :
    diag u X ≤ diag v X := by
  let := Fintype.ofFinite X
  apply make_le.mpr
  unfold Pack.Takes
  rw [Pack.diag_rat,Pack.diag_rat,shared_decomp (J:=J)]
  exact Board.Res.pure_label ((Board.supp_shared u X).trans h) (fun _ => Board.Pure.one _)

lemma below_diag [Nonempty J] (U : Pack S) (h : U.B.supp ⊆ Set.range u) :
    make U ≤ diag u U.X := by
  let := Fintype.ofFinite U.X
  apply make_le.mpr
  unfold Pack.Takes
  rw [Pack.diag_rat]
  let g : U.X → U.X → ℚ := fun i x => U.rat i * if x = i then 1 else 0
  have e : U.rat = ∑ i, g i := by
    ext y
    simp [g]
  rw [e]
  exact Board.Res.pure_label h (fun i => (U.B.pure_const _).mul (Board.Pure.one _))

end Tile

end
end Ledger
