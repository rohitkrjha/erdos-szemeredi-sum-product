import PlaneSource
import SeparationCost

/- The upper bound at a two-site placement needs only a
separated expansion of the coefficients. The two index groups
may be arbitrary local functions. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
namespace Ledger
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open Separate SeparationCost

abbrev Fits (p : ℕ) (W : ℝ) (e : ℕ) (D : Finset Plane)
    {X : Type} [Finite X] (B : Board Plane X) (u : X → ZMod p) (a : ℝ) :=
  Ledger.Lift charges p (temp W e) (withinSet D) B u a

namespace WireBudget
variable {X Y I : Type} [Finite I] {L : Board Plane I} {x y : Plane}
  {f : I → X} {g : I → Y} {p D : ℕ} [Fact p.Prime]
  {W a : ℝ} {S : Finset Plane}
  {A : X → Y → ZMod p}

omit [Finite I] in
lemma line_to_array {U : Type} [Fintype U] (left : X → U → ZMod p) (right : Y → U → ZMod p)
    (hx : L.At x f) (hy : L.At y g) :
    (Board.wire x y U).Res (wire U (ZMod p)) L
      (fun i => ∑ u, left (f i) u * right (g i) u) := by
  rw [Board.res_iff]
  let a := fun z : (U × U) × I => left (f z.2) z.1.1
  let b := fun z : (U × U) × I => right (g z.2) z.1.2
  have ha : ((Board.wire x y U).prod L).At x a := by
    intro i j h
    exact congrArg₂ left (hx _ _ h.2) (h.1.1 rfl)
  have hb : ((Board.wire x y U).prod L).At y b := by
    intro i j h
    exact congrArg₂ right (hy _ _ h.2) (h.1.2 rfl)
  refine ⟨_,ha.pure.mul hb.pure,fun i => ?_⟩
  rw [Fintype.sum_prod_type]
  simp [wire,a,b]

lemma matrix (hx : L.At x f) (hy : L.At y g) (h : Bound a A) :
    Fits p W D S L (fun i => A (f i) (g i)) (dist x y * a) := by
  obtain ⟨r,hr,U,ht,hu,left,right,he⟩ := h
  have heq : (fun i => A (f i) (g i)) =
      (fun i => ∑ u, left (f i) u * right (g i) u) := funext fun _ => he _ _
  rw [heq]
  rcases isEmpty_or_nonempty U with h|h
  · rw [show (fun i => ∑ u, left (f i) u * right (g i) u) = 0 by ext;simp]
    exact Lift.zero ..
  have hcost : log (Nat.card U) ≤ a := by
    rw [Nat.card_eq_fintype_card]
    exact (Real.log_le_iff_le_exp (by positivity)).mpr ((Nat.cast_le.mpr hu).trans hr)
  exact ((Lift.line (ρ:=temp W D) (F:=withinSet S) ready.geom x y U).move (line_to_array left right hx hy)).mono
    (mul_le_mul_of_nonneg_left hcost dist_nonneg)

end WireBudget

end
end Ledger
