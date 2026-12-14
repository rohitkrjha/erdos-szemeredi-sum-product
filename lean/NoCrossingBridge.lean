import CrossingReduction
import CrossingStatement
import CrossingProof.NoCrossing

/- The four-terminal implication needs only the NoCrossing statement, with no instance or geometric hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

namespace Square.Bridge

open Filter
variable {w c : ℕ}

def lifted (t : Term w) : SumProductProof.Crossing.Term w :=
  ⟨t.u,t.v,t.width.le,t.A,t.B,t.C,t.D,-(t.denom : ℤ)⟩

lemma small {t : Term w} (h : t.small (c*w)) : (lifted t).Small c := by
  obtain ⟨he,a,b,d,e⟩ := h
  have u {v r : ℕ} {A : Table (Label w) ℤ v r} (f : Fits A (c*w))
      (x i j) : |A x i j| ≤ (2:ℤ)^(c*w) := by
    have g := f x i j
    unfold Dyad.box at g
    exact_mod_cast g
  refine ⟨?_,u a,u b,u d,u e⟩
  simp only [lifted,abs_neg,Nat.abs_cast]
  exact_mod_cast he

lemma read_lifted (t : Term w) (x y z l : Label w) :
    (2:ℝ)^(lifted t).e * ((lifted t).contract x y z l:ℝ) = t.read ((x,z),(y,l)) := by
  change (2:ℝ)^(-(t.denom:ℤ)) * ((t.total ((x,z),(y,l))):ℝ) = _
  rw [zpow_neg,zpow_natCast,Term.read,Dyad.box,div_eq_mul_inv,mul_comm]

theorem rule (h : Ledger.Square.Crossing) : SumProductProof.CrossingRule := by
  intro a d hd
  obtain ⟨b,g⟩ := h a d hd
  refine ⟨b,?_⟩
  filter_upwards [g] with w hw
  obtain ⟨I,_,T,r,hT,e⟩ := hw
  let v := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I,fun i => lifted (T (v i)),r,fun i => small (hT _),?_⟩
  intro x y z l
  simp_rw [read_lifted]
  rw [Equiv.sum_comp v (fun i => (T i).read ((x,z),(y,l)))]
  exact e ((x,z),(y,l))

end Square.Bridge

/-- The exact modular NoCrossing interface implies a strict four-point witness. -/
theorem noCrossing_implies_nonTree (h : ¬ SumProductProof.CrossingRule) : NonTree :=
  Square.non_tree (fun k => h (Square.Bridge.rule k))

/-- A strict four-point witness from the independent crossing proof. -/
theorem nonTree_independent : NonTree :=
  noCrossing_implies_nonTree SumProductProof.no_crossing

end
end Ledger
