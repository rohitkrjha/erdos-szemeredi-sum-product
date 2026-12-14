import CrossingProof.StageRows
import CrossingProof.TwinColumns

/- Chapter 8. §8.7. One pair of unit postings per root or bit is balanced against the page with the same stamp. Port colors are tested against reversal. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

def hit (r : S.Tile) : Multiset B.Stamp := if S.initial r then {S.tag r} else 0

def rootCols : Columns s S.Row (Bool × B.Stamp) := equal s
  (S.mux (fun _ => 0) (fun _ => 0) S.hit)
  (S.mux (fun a => {a.1}) (fun _ => 0) (fun _ => 0))

def bitCols : Columns s S.Row (Bool × B.Message) := equal s
  (S.mux (fun _ => 0) (fun _ => 0) S.offer)
  (S.mux (fun a => tab (B.headBit a)) (fun a => tab (B.lineBit a)) (fun _ => 0))

def colorCols : Columns s S.Row (Socket S.Color) := plain s
  (S.mux (fun _ => 0) (fun _ => 0) (First.portCharge S.ports))

variable (h : Multiset B.Mark) (l : Multiset B.Line) (t : Multiset S.Tile) (x : s.Input)

lemma hits : (t.map S.hit).sum = S.roots t := by
  unfold roots
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons r t ih =>
    rw [map_cons,sum_cons,hit,filter_cons,map_add,ih]
    split <;> simp

lemma root_check : S.rootCols.holds (S.rows h l t) x ↔ S.roots t = h.map Prod.fst := by
  rw [rootCols,equal_iff,Slots.total_apply,Slots.total_apply,S.row_sum,S.row_sum]
  have g : (h.map fun r => ({r.1} : Multiset B.Stamp)).sum = h.map Prod.fst := by
    simpa only [map_map,Function.comp_def] using sum_map_singleton (h.map Prod.fst)
  simp only [g,S.hits,sum_map_zero,add_zero,zero_add]

lemma bit_check : S.bitCols.holds (S.rows h l t) x ↔ S.replies t = B.wants h l := by
  rw [bitCols,equal_iff,Slots.total_apply,Slots.total_apply,S.row_sum,S.row_sum]
  simp only [sum_map_zero,add_zero,zero_add]
  rfl

lemma color_check : S.colorCols.holds (S.rows h l t) x ↔ Bal S.ports t := by
  rw [colorCols,plain_iff,S.row_sum]
  simp only [sum_map_zero,zero_add]
  exact First.ports_iff _ _

end SumProductProof.Second.Stage

end

