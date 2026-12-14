import CrossingProof.OldTests
import CrossingProof.PriceChecks

/- Chapter 8. §8.7. The second multiset description uses three row types and three families of coordinates. The cap is Nℓ^(P−10000). The optional key is constant at this stage. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

abbrev Prior (B : Book s) := Unit ⊕ Unit ⊕ Unit ⊕ Unit ⊕ B.A.Coord
abbrev Coord := S.Interior ⊕ Prior B ⊕ S.u.D

def tests : Columns s S.Row S.Coord := S.inside.plus (S.previous.plus S.bill)

abbrev output : Soup s where
  Row := S.Row
  Coord := S.Coord
  coord_ne := ⟨.inr (.inr S.u.costGate.τ)⟩
  Key := Unit
  charge := S.tests.row
  extCharge p b := S.tests.ext (p,b)
  threshold := S.tests.threshold
  weight := S.weight
  weight_bound := S.wlimit
  exp := S.exponent
  key _ := ()
  cap := sizeCap s

lemma small : S.output.SmallB := le_rfl

variable {p : B.Profile} (a : S.Pack p)

lemma packet_card : (S.packet a).card = p.volume + ∑ i, (a i).rows.card := by
  rw [packet,rows,card_add,card_map,card_add,card_map,card_map,p.pages_count,card_map,S.records_card]

lemma checks (x : s.Input) :
    S.tests.holds (S.packet a) x ↔ p.Allowed x ∧ S.accepts a := by
  rw [tests,Columns.both,Columns.both,S.previous_iff,S.bill_iff]
  exact and_iff_right (S.packet_ok a x)

lemma term : S.output.term (S.packet a) = (2:ℝ)^S.power a * S.factor a := by
  change (2:ℝ)^((S.packet a).map S.exponent).sum * (((S.packet a).map S.weight).prod : ℤ) = _
  rw [S.exponent_eq,S.weight_eq]

end SumProductProof.Second.Stage

end

