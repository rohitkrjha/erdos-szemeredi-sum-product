import LedgerComparison
import RationalRules
import RationalMovement
import MarkedEstimate

/- The remaining geometric input. The comparison uses upper bounds
along paths and paired lower bounds for two opposite triangles. No
formula on general polygons is required. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

structure Calibrated (H : Book S) : Prop where
  geom : Geometric H
  test : Tested H
  pair (s t : S) : H.width {s,t} = dist s t
  mono {A D : Finset S} (ha : A.Nonempty) (h : A ⊆ D) : H.width A ≤ H.width D
  attach {D : Finset S} {s : S} (hs : s ∈ D) (t : S) :
    H.width (insert t D) ≤ H.width D + dist t s
  triangle (a b c : S) :
    dist a b + dist b c + dist c a ≤ H.width {a,b,c} + H.width {-a,-b,-c}
  equal {J X : Type} [Fintype J] [Nonempty J] [Finite X] [Nonempty X] (u : J → S) :
    H.val (Board.shared u X) (shared J X ℤ) =
      ↑(H.width (Finset.univ.image u) * log (Nat.card X))

/-- One reference line separated from the origin and an integral book. -/
structure Source where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  offset : E
  axis : E
  unit : ‖axis‖ = 1
  sep : ∀ x : ℝ, 1 ≤ ‖offset + x • axis‖
  book : Book E
  ready : Calibrated book

attribute [instance] Source.group Source.space

class Drawing where
  source : Source
  u : source.E
  v : source.E
  one_u : ‖u‖ = 1
  one_v : ‖v‖ = 1
  bend : ℝ

abbrev Plane [f : Drawing] := f.source.E
abbrev width [f : Drawing] := f.source.book.width
abbrev flare [f : Drawing] := f.bend
abbrev axisX [f : Drawing] : Plane := f.u
abbrev axisY [f : Drawing] : Plane := f.v
abbrev charges [f : Drawing] : Book Plane := f.source.book

theorem ready [f : Drawing] : Calibrated charges := f.source.ready


end
end Ledger
