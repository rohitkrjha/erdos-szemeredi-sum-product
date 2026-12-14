import CrossingProof.PacketExchange
import CrossingProof.KeyLookup
import CrossingProof.TableSizes

/- Chapter 8. §8.7. A compressed record consults only the short cell identifier for its root and terminal information. Present fields copy the key from the row. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

lemma cell_short : (tiny S.Cell).len ≤ fan s :=
  S.cell_bits.trans (s.B_mono (by decide))

def first? (a : S.Cell) : Option (Len s) :=
  if (S.u.kit a.1).terminal a.2 = some ⟨0,(S.u.kit a.1).pos⟩ then some a.1 else none

omit [s.Ample] in
lemma hit_eq (r : S.Tile) : S.hit r = item ((S.first? r.2).map (r.1,·)) := by
  unfold hit first? initial lib tag
  dsimp only
  split <;> rfl

lemma root_run : Emit s S.rowCode (bool.prod (stampCode B)) 6 S.rootCols.row := by
  have t := Easy.id (w:=fan s) (k:=0) S.tileCode
  have u : PacketList s S.tileCode (stampCode B) S.hit := by
    rw [funext S.hit_eq]
    exact with_key t.fst t.snd S.cell_short S.first?
  exact S.exchange .empty .empty u
    (.one (Easy.id (w:=fan s) (k:=fee s 0) B.markCode).fst) .empty .empty

def reply (a : S.Cell) : Option (B.Pin × Bool) :=
  ((S.u.kit a.1).terminal a.2).map fun i => (⟨a.1,i⟩,(S.u.kit a.1).bit a.2)

omit [s.Ample] in
lemma reply_eq (r : S.Tile) :
    S.offer r = item ((S.reply r.2).map fun p => ((r.1,p.1),p.2)) := by
  unfold offer Knit.sendBit reply lib tag
  dsimp only
  cases (S.u.kit r.2.1).terminal r.2.2 <;> rfl

end SumProductProof.Second.Stage

end

