import WireProduct

/- When adding two tensors it suffices to use all outstanding
wires on both sides. The support of the sum stays inside D. -/
set_option autoImplicit false
set_option maxHeartbeats 715000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} [Finite X] [Finite Y] {B : Board S X} {D : Finset S}
    {x y : X → ℤ} {H : Book S} {p : ℕ} {ρ a : ℝ} {R : S → S → Prop}

def Inside (D : Finset S) (R : S → S → Prop) :=
  ∀ s t, R s t → s ∈ D ∧ t ∈ D

omit [Finite X] in
lemma Inside.extra (hr : Inside D R) (hs : B.supp ⊆ D) {s t : S} (h : R s t) (J : Type) :
    (B.prod (Board.wire s t J)).supp ⊆ D := by
  apply Set.Subset.trans (B.supp_prod _)
  refine Set.union_subset hs (Set.Subset.trans (Board.supp_prod _ _) ?_)
  apply Set.union_subset
  · exact (Board.supp_atom s J).trans (Set.singleton_subset_iff.mpr (hr _ _ h).1)
  · exact (Board.supp_atom t J).trans (Set.singleton_subset_iff.mpr (hr _ _ h).2)

omit [Finite X] [Finite Y] in
lemma tmul_add_left (x y : X → ℤ) (z : Y → ℤ) :
    tmul (x+y) z = tmul x z + tmul y z := by
  ext
  simp [add_mul]

lemma Ride.add_plain (hx : Ride H p ρ R B x a) (hy : Plain H p ρ B y a)
    (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R) :
    Ride H p ρ R B (x+y) (a+H.toll D) := by
  induction hx with
  | plain h => exact .plain (h.add hy hD hs)
  | @drop _ _ _ _ _ s t h J _ _ _ ih =>
    apply Ride.drop h J
    rw [tmul_add_left,add_right_comm]
    exact ih (hy.product (Plain.wire H p ρ s t J)) (hr.extra hs h J)

lemma Ride.add (hx : Ride H p ρ R B x a) (hy : Ride H p ρ R B y a)
    (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R) :
    Ride H p ρ R B (x+y) (a+H.toll D) := by
  induction hx with
  | plain h =>
    rw [add_comm _ y]
    exact hy.add_plain h hD hs hr
  | @drop _ _ _ _ _ s t h J _ _ _ ih =>
    apply Ride.drop h J
    rw [tmul_add_left,add_right_comm]
    exact ih (hy.product (.plain (Plain.wire H p ρ s t J))) (hr.extra hs h J)


end
end Ledger
