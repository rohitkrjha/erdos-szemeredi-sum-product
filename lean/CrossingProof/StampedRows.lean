import CrossingProof.Synchronized
import CrossingProof.Weights

/- Chapter 8. §8.6. Stamped panel records. One identified root per address verifies the external input. Only the root at address zero supplies the affine constants and pin shift. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

abbrev capacity (s : Scale) := s.N * s.B (peak + 30000)

structure Library (s : Scale) where
  D : Type
  [finite : Finite D]
  L : Kit s.ports D
  C : CostGate D
attribute [instance] Library.finite

namespace Library
variable {s : Scale} (B : Library s)

abbrev Row := s.Header × B.L.R
abbrev head (x : s.Input) (a : s.Setting) (p : s.pid) : s.Header := (p,x p,a.1)
def first (r : B.L.R) := B.L.terminal r = some ⟨0,B.L.pos⟩
def identity (r : B.Row) : s.pid × Bool := (r.1.1,r.1.2.1)
def anchor (r : B.Row) := B.first r.2 ∧ r.1.1 = s.zeroID
def adjust (i : s.Pin) (d : B.D) := B.C.slope d * (-(i.val : ℤ)) - B.C.limit d
def delta (r : B.Row) := B.L.charge r.2 + if B.anchor r then B.adjust r.1.2.2 else 0
def power (r : B.Row) := B.L.charge r.2 B.C.τ + if B.anchor r then -(r.1.2.2.val : ℤ) else 0

def roots (m : Multiset B.Row) := m.filter fun r => B.first r.2
def marked (m : Multiset B.Row) := (B.roots m).map B.identity
def markAll (x : s.Input) := Multiset.tab fun p => (p,x p)
def aggregate (m : Multiset B.Row) := (m.map B.delta).sum
def exponent (m : Multiset B.Row) := (m.map B.power).sum
def term (m : Multiset B.Row) : ℝ := (2:ℝ)^B.exponent m * (m.map (fun r => B.L.wt r.2)).prod

structure Checks (x : s.Input) (m : Multiset B.Row) : Prop where
  marks : B.marked m = markAll x
  gate : ∀ d, B.aggregate m d ≤ 0
  cap : m.card ≤ capacity s
  lo : -(s.D : ℤ) ≤ B.exponent m
  hi : B.exponent m ≤ 0

abbrev Job (x : s.Input) := Σ a : s.Setting, ∀ p, B.L.Cfg (s.words x a p)
variable {x : s.Input}

def rows (t : B.Job x) := ∑ p, (t.2 p).rows.map (Prod.mk (head x t.1 p))
def price (t : B.Job x) := ∑ p, B.L.cost (t.2 p).rows
def accepted (t : B.Job x) := B.C.Accept (s.power t.1) (B.price t)
def packed (t : B.Job x) := B.C.exponent (s.power t.1) (B.price t)

def Feasible := ∀ x (t : B.Job x), B.accepted t →
  (∑ p, (t.2 p).rows.card) ≤ capacity s ∧ -(s.D : ℤ) ≤ B.packed t ∧ B.packed t ≤ 0

end Library

end SumProductProof.First

end

