import CrossingProof.GroupBounds
import CrossingProof.UniqueVector

/- Chapter 8. §8.7. Types for the header, packets and whole summary of one key. A zero-length packet list is legal. The group itself must be nonempty. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

abbrev Len (s : Scale) := Fin (listCap s+1)
abbrev Count (s : Scale) := Fin (groupCap s+1)
abbrev Amount (s : Scale) := Signed (width s)
abbrev Core (s : Scale) := Count s × Amount s
instance finiteAmount (s : Scale) : Finite (Amount s) := (signed (width s)).finite_dom

namespace Book
variable (B : Book s)
abbrev Block := B.A.Coord × Amount s
abbrev Vec (m : Len s) := Vector B.A.Coord (width s) m.val
abbrev Header := B.A.Key × Core s
abbrev Field (m : Len s) := B.Header × B.Vec m
abbrev Job := Σ m : Len s, Core s × B.Vec m

def field (k : B.A.Key) (j : B.Job) : B.Field j.1 := ((k,j.2.1),j.2.2)

def ordered {m : Len s} (v : B.Vec m) : Prop :=
  letI := B.fmt.coord.order
  Canonical v

def reports (j : B.Job) (g : Multiset B.A.Row) :=
  B.ordered j.2.2 ∧ j.2.1.1.val = g.card ∧ j.2.1.2.val = B.A.exponent g ∧
    read j.2.2 = B.A.charges g

def pure (k : B.A.Key) (g : Multiset B.A.Row) := ∀ r ∈ g, B.A.key r = k

def describes (k : B.A.Key) (j : B.Job) (g : Multiset B.A.Row) :=
  g ≠ 0 ∧ B.pure k g ∧ B.reports j g

lemma reported_length {j : B.Job} {g : Multiset B.A.Row} (h : B.reports j g) :
    supportSize (B.A.charges g) = j.1.val := by
  let := B.fmt.coord.order
  rw [← h.2.2.2]
  exact Canonical.size h.1
end Book

end SumProductProof.Second

end

