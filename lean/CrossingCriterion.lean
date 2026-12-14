import DictionaryNetworks
import SquareSimulation

/- A formulation using a dyadic denominator and exactly the allowed bit budget in every summand. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Square
noncomputable section
open Classical
open Real (log exp)

open Dyad Menu Filter
open scoped Pointwise
variable {X Y Z K : Type} {w u v m n i j c b : ℕ}

structure Term (w : ℕ) where
  u : ℕ
  v : ℕ
  width : u+v=w
  A : Table (Label w) ℤ u v
  B : Table (Label w) ℤ u v
  C : Table (Label w) ℤ u v
  D : Table (Label w) ℤ u v
  denom : ℕ

def Term.small (t : Term w) (h : ℕ) := t.denom ≤ h ∧
    Fits t.A h ∧ Fits t.B h ∧ Fits t.C h ∧ Fits t.D h

def Term.total (t : Term w) (x : Duo w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b, t.A x.1.1 i b * t.B x.2.1 i a * t.C x.1.2 j a * t.D x.2.2 j b

def Term.read (t : Term w) (x : Duo w) : ℝ := (t.total x:ℝ)/box t.denom
def demand (x : Duo w) : ℝ := if x.1.1 = x.1.2 ∧ x.2.1 = x.2.2 then 1 else 0

def Resolves (w a d c : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Term w),
    Fintype.card I ≤ 2^(w/d) ∧ (∀ i, (t i).small (c*w)) ∧
      ∀ x, Close (a*w) (demand x) (∑ i, (t i).read x)

def Crossing := ∀ a d : ℕ, 0 < d → ∃ c, ∀ᶠ w in atTop, Resolves w a d c

lemma Term.small.mono {t : Term w} (h : t.small c) (e : c ≤ b) : t.small b :=
  ⟨h.1.trans e,h.2.1.mono e,h.2.2.1.mono e,h.2.2.2.1.mono e,h.2.2.2.2.mono e⟩

lemma demand_eq (x : Duo w) : demand x = ((target w).x x : ℝ) := by
  change demand x = ((wire (Label w) ℤ x.1 * wire (Label w) ℤ x.2 : ℤ) : ℝ)
  simp only [wire,demand,ite_mul,one_mul,zero_mul,← ite_and]
  split <;> simp


end
end Ledger.Square
