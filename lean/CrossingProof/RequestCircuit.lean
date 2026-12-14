import CrossingProof.PacketExchange
import CrossingProof.KeyLookup
import CrossingProof.TableSizes

/- Chapter 8. §8.7. A table computes the first position or the successor from a length or a position, respectively. It returns no address after the end. The key is copied outside the table. -/
set_option autoImplicit false
set_option maxHeartbeats 2050000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns
variable [s.Ample]

lemma len_short (s : Scale) [s.Ample] : (fin (listCap s+1)).len ≤ fan s :=
  (len_fin _).le.trans ((small_log s).trans (s.B_mono (by decide)))

lemma pos_short (s : Scale) [s.Ample] : (tiny (Pos s)).len ≤ fan s :=
  (pos_bits s).trans (s.B_mono (by decide))

def needed (m : Len s) (i : ℕ) : Option (Pos s) :=
  if h : i < m.val then some ⟨m,⟨i,h⟩⟩ else none

omit [s.Ample] in
lemma request_eq (k : B.A.Key) (m : Len s) (i : ℕ) :
    B.request k m i = item ((needed m i).map (k,·)) := by
  unfold request needed
  split <;> rfl

lemma starts (B : Book s) :
    PacketList s B.markCode (placeCode B) (fun a => B.start a.1) := by
  have h := (Easy.id (w:=fan s) (k:=0) B.markCode).fst
  simp only [start,request_eq]
  exact with_key h.fst h.snd (len_short s) (fun m => needed m 0)

lemma successors (B : Book s) :
    PacketList s B.lineCode (placeCode B) (fun a => B.step a.1) := by
  have h := (Easy.id (w:=fan s) (k:=0) B.lineCode).fst
  simp only [step,request_eq]
  exact with_key h.fst h.snd (pos_short s) (fun j => needed j.1 (j.2.val+1))

lemma chain_run : Emit s S.rowCode (bool.prod (placeCode B)) 6 S.chainCols.row :=
  S.exchange (starts B) (successors B) .empty .empty
    (.one (Easy.id (w:=fan s) (k:=fee s 0) B.lineCode).fst) .empty

end SumProductProof.Second.Stage

end

