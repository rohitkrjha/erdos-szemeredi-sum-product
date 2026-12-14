import CrossingProof.AxisFlip

/- Chapter 8. §8.5. A subblock preserves its low bits and all their switches. Each half is a subblock, and a switch at the new highest bit exchanges the two halves. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Bitonic

open SumProductProof.Host
variable {α β : Type} {b n : ℕ}

/-- The map of local positions into a larger array. -/
structure Frame (n b : ℕ) where
  map : Pos n → Pos b
  size : n ≤ b
  bit (i : Pos n) (j : Fin n) : (map i).val.testBit j.val = i.val.testBit j.val
  move (i : Pos n) (j : Fin n) : flip (j.castLE size) (map i) = map (flip j i)

namespace Frame
def whole (b : ℕ) : Frame b b := ⟨id,le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩

variable (e : Frame (n+1) b)

def first : Frame n b where
  map := e.map ∘ left
  size := (Nat.le_succ n).trans e.size
  bit i j := e.bit (left i) j.castSucc
  move i j := (e.move (left i) j.castSucc).trans (congrArg e.map (below_left j i))

def second : Frame n b where
  map := e.map ∘ right
  size := (Nat.le_succ n).trans e.size
  bit i j := by
    have t := e.bit (right i) j.castSucc
    refine t.trans ?_
    rw [right_bit _ j.castSucc.isLt,ite_eq_right (by simp; omega),Fin.val_castSucc]
  move i j := (e.move (right i) j.castSucc).trans (congrArg e.map (below_right j i))

lemma first_top (i : Pos n) : (e.first.map i).val.testBit n = false :=
  (e.bit (left i) (Fin.last _)).trans (high_bit i le_rfl)
lemma second_top (i : Pos n) : (e.second.map i).val.testBit n = true := by
  refine (e.bit (right i) (Fin.last _)).trans ?_
  rw [right_bit _ (Fin.last _).isLt]
  exact ite_eq_left rfl

def axis : Fin b := ⟨n,e.size⟩
lemma across (i : Pos n) : flip e.axis (e.first.map i) = e.second.map i :=
  (e.move _ (Fin.last _)).trans (congrArg e.map (top_left i))
lemma back (i : Pos n) : flip e.axis (e.second.map i) = e.first.map i :=
  (e.move _ (Fin.last _)).trans (congrArg e.map (top_right i))
end Frame

end SumProductProof.Bitonic

end

