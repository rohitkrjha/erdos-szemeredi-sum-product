import BoardPacketAction
import BoardWordDeletion

/- Two independent indices. The marked index is at M and the
test index is shared only by A and T. One unused row coordinate
at the tested position is harmless. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace SelectedPosition
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ListArrays FourSites MarkedWords WordDeletion
open PacketAction (act)
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}

abbrev Trial (X D Y Q W U : Type) (m : ℕ) :=
  (Fin (m+1) × Fin (m+1) × Fin (m+1) × W) × (Fin (m+1) → Index X D Y Q W U)
abbrev Final (X D Y Q W U B : Type) (m : ℕ) :=
  Trial X D Y Q W U m × B × B

def record (g t : ℝ) (X D Y Q W U : Type) (m : ℕ) : Board Plane (Trial X D Y Q W U m) :=
  (quad A (M t) (T g) (T g) _ _ _ _).prod ((layout g t X D Y Q W U).pow (m+1))

def finish (g t : ℝ) (X D Y Q W U B : Type) (m : ℕ) :
    Board Plane (Final X D Y Q W U B m) :=
  (record g t X D Y Q W U m).prod (Board.wire A (T g) B)

lemma support : (record g t X D Y Q W U m).supp ⊆ sites g t :=
  (Board.supp_prod ..).trans (Set.union_subset (on_sites amem mmem tmem tmem)
    ((Board.supp_pow ..).trans ListArrays.support))

lemma last_support : (finish g t X D Y Q W U B m).supp ⊆ sites g t :=
  (Board.supp_prod ..).trans (Set.union_subset support
    ((Board.supp_prod ..).trans (Set.union_subset
      ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr amem))
      ((Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr tmem)))))

omit F
def keep (x : Index X D Y Q W U) (r : W) : Index X D Y Q W W :=
  (x.1,x.2.1,x.2.2.1,r)

def tested (j : Fin (m+1)) (x : Trial X D Y Q W U m) :=
  keep (x.2 j) x.1.2.2.2

def chosen (j : Fin (m+1)) (x : Final X D Y Q W U B m) := (tested j x.1,x.2)

def adjust (x : Index X D Y Q W U) (r : U) : Index X D Y Q W U :=
  (x.1,x.2.1,x.2.2.1,r)

def substitute (j : Fin (m+1)) (x : Fin (m+1) → Index X D Y Q W U) (r : U)
    (l : Fin (m+1)) := if l = j then adjust (x l) r else x l

@[simp] lemma replaced (j : Fin (m+1)) (x : Trial X D Y Q W U m) (r : U) :
    substitute j x.2 r j = PacketAction.row (tested j x) r := by
  simp [substitute,PacketAction.row,tested,keep,adjust]

@[simp] lemma others (j : Fin (m+1)) (x : Fin (m+1) → Index X D Y Q W U) (r : U) :
    drop j (substitute j x r) = drop j x := by
  funext i
  simp [drop,substitute,j.succAbove_ne]
variable [CommSemiring K] [NeZero m]
def ideal (R : Index X D Y Q W U → K) (I : Index X D Y Q W W → K)
    (m : ℕ) (x : Trial X D Y Q W U m) : K :=
  if x.1.1 = x.1.2.2.1 ∧ x.1.2.1 = x.1.1 then
    I (tested x.1.1 x) * tpow R m (drop x.1.1 x.2)
  else 0

def overall (R C : Index X D Y Q W U → K) (P E : PacketAction.Result X D Y Q W B → K)
    (m : ℕ) [NeZero m] (x : Final X D Y Q W U B m) : K :=
  if x.1.1.1 = x.1.1.2.2.1 then
    if x.1.1.2.1 = x.1.1.1 then
      E (chosen x.1.1.1 x) * tpow R m (drop x.1.1.1 x.1.2)
    else
      P (chosen x.1.1.1 x) *
        word R C m (smaller x.1.1.1 x.1.1.2.1,drop x.1.1.1 x.1.2)
  else 0

lemma matched (R C : Index X D Y Q W U → K) (I : Index X D Y Q W W → K) :
    overall R C 0 (tmul I (wire B K)) m =
      tmul (ideal R I m) (wire B K) := by
  funext x
  simp only [overall,ideal,tmul_apply,chosen,Pi.zero_apply,ite_and]
  split_ifs <;> simp [mul_assoc,mul_comm]

end
end SelectedPosition
