import PriceHomogeneity
import PlaneSource

/- Translation of grouped coordinates and the geometric axioms of a book. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}

variable {S R X : Type} [Finite X]

lemma Tariff.val_send (p : Tariff S) (f : R → S) (B : Board R X) (x : X → ℤ) :
    p.val (B.map f) x = (p.pull f).val B x := by
  by_cases h : x = 0
  · simp [h]
  rw [p.live _ h,Tariff.live _ _ h,p.pull_cost]
  rfl

omit [NormedSpace ℝ E] [Finite X] in
lemma Board.shift_map (B : Board E X) (d : E) :
    B.shift d = B.map (fun a => a+d) := by
  ext s x y
  constructor
  · rintro h i rfl
    change B.rel (i + d - d) x y at h
    simpa using h
  exact fun h => h (s-d) (sub_add_cancel _ _)

lemma Isometric.geometric (h : Isometric p) : Geometric p.book := by
  constructor
  · intro Y _ B f d
    have t := h.translate id d
    rw [Tariff.pull_id] at t
    rw [p.to_book,p.to_book,B.shift_map,p.val_send]
    exact congrArg (fun a : Tariff E => a.val B f) t
  intro s t J _ _
  rw [p.edge_book,h]


end
end Ledger
