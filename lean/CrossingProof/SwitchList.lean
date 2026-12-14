import CrossingProof.SortRec
import CrossingProof.AxisFlip

/- Chapter 8. §8.5. An explicit list of parallel comparator layers. The direction is either fixed, or given by a single higher bit. The schedule of a subblock is shared by its two halves. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

abbrev Mode (b : ℕ) := Bool ⊕ Fin b
structure Layer (b : ℕ) where
  axis : Fin b
  mode : Mode b

def rising (d : Mode b) (i : Pos b) : Bool :=
  d.elim id (fun k => !(i.val.testBit k.val))
def smaller (l : Layer b) (i : Pos b) : Bool := rising l.mode i ^^ i.val.testBit l.axis.val
def advance [LinearOrder α] (x : Block b α) (l : Layer b) : Block b α :=
  fun i => choose (smaller l i) (x i) (x (flip l.axis i))

noncomputable def sweep (b : ℕ) (d : Mode b) : (n : ℕ) → n ≤ b → List (Layer b)
  | 0,_ => []
  | n+1,e => ⟨⟨n,e⟩,d⟩ :: sweep b d n ((Nat.le_succ n).trans e)

noncomputable def phases (b : ℕ) : (n : ℕ) → n ≤ b → Mode b → List (Layer b)
  | 0,_,_ => []
  | n+1,e,d => phases b n ((Nat.le_succ n).trans e) (.inr ⟨n,e⟩) ++ sweep b d (n+1) e

def layers (b : ℕ) := phases b b le_rfl (.inl true)

lemma length_sweep (d : Mode b) (e : n ≤ b) : (sweep b d n e).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sweep,List.length_cons,ih]

lemma length_phases (e : n ≤ b) (d : Mode b) : (phases b n e d).length ≤ n^2 := by
  induction n generalizing d with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [phases,List.length_append,length_sweep]
    exact (Nat.add_le_add_right (ih ((Nat.le_succ n).trans e) _) (n+1)).trans (by nlinarith)

lemma length_layers : (layers b).length ≤ b^2 := length_phases le_rfl _

end SumProductProof.Bitonic

end

