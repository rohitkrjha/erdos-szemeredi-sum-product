import CrossingProof.RotationNet
import CrossingProof.FaceLabels
import CrossingProof.Panel
import CrossingProof.TerminalCount

/- Chapter 8. §8.3. Mark port zero at a terminal. Priority codes occupy two consecutive intervals, so each marked port has lower code than each unmarked one. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}

def mark (t : Option (Fin b)) (p : Port) := if p = 0 then t else none

def key (a : Fin M) (t : Option (Fin b)) (p : Port) : Fin (8*M) :=
  ⟨4*a.val+p.val+(if mark t p = none then 4*M else 0),by
    have : p.val < 4 := p.isLt
    split <;> omega⟩

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)

def runs (hi : Injective name) : Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨v,i⟩ ⟨w,j⟩ e
    have a := congrArg Fin.val e
    have : i.val < 4 := i.isLt
    have : j.val < 4 := j.isLt
    have := (name v).isLt
    have := (name w).isLt
    dsimp only [key] at a
    clear e
    obtain ⟨h,g⟩ : (name v).val = (name w).val ∧ i.val = j.val := by split_ifs at a <;> omega
    exact Prod.ext (hi (Fin.ext h)) (Fin.ext g)
  priority := by
    intro d e hd he
    rw [Fin.le_def]
    simp [key,hd,he]
    have : d.2.val < 4 := d.2.isLt
    have := (name d.1).isLt
    omega

variable (hi : Injective name)
lemma mark_eq (v : V) (p : Port) (i : Fin b) :
    (runs G t name hi).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
  simp [runs,mark]
lemma each_iff (i : Fin b) :
    (∃! d, (runs G t name hi).mark d = some i) ↔ ∃! v, t v = some i := by
  simp [ExistsUnique,mark_eq]

def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1

end SumProductProof.PanelChecker

end

