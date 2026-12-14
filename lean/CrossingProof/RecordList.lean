import CrossingProof.GuessOrder
import CrossingProof.Mentioned

/- Chapter 8. §8.7. Flatten the guessed rows and their actual posting slots. Empty rows post zero to one fixed coordinate, without adding a choice of padding. -/
set_option autoImplicit false
set_option maxHeartbeats 1790000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)


abbrev Address := Index s × B.fmt.entries.I

def location (v : B.Pad) (i : B.Address) :=
  (v i.1).elim (Classical.arbitrary B.A.Coord) (B.fmt.entries.dst i.2)

def value (v : B.Pad) (i : B.Address) := (v i.1).elim 0 (B.fmt.entries.amt i.2)

lemma record_total (v : B.Pad) :
    net (B.location v) (B.value v) = B.A.charges (Slots.contents v) := by
  rw [Soup.charges,Slots.sum_contents,net,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [location,value]
  cases v i with
  | none => simp
  | some r => exact (B.fmt.entries.spec r).symm

lemma record_count : Nat.card B.Address ≤ listCap s := by
  rw [Address,Nat.card_prod,Nat.card_fin]
  exact (Nat.mul_le_mul_left _ B.fmt.entries.count).trans (capacity_slots s)

end SumProductProof.Second.Book

end

