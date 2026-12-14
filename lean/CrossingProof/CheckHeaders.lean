import CrossingProof.StageRows
import CrossingProof.TwinColumns

/- Chapter 8. §8.7. A threshold of one is used precisely for the header key. Every packet request is a pair of opposite unit postings indexed by key, length and packet ordinal. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

def headerCols : Columns s S.Row B.A.Key where
  row := S.mux (fun a => postAt a.1.1 1) (fun _ => 0) (fun _ => 0)
  ext _ := 0
  threshold _ := true

def chainCols : Columns s S.Row (Bool × B.Place) := equal s
  (S.mux (fun a => B.start a.1) (fun a => B.step a.1) (fun _ => 0))
  (S.mux (fun _ => 0) (fun a => {a.1}) (fun _ => 0))

variable (h : Multiset B.Mark) (l : Multiset B.Line) (t : Multiset S.Tile) (x : s.Input)

lemma header_check : S.headerCols.holds (S.rows h l t) x ↔ B.HeadersOk h := by
  rw [HeadersOk,nodup_iff_count_le_one]
  unfold holds headerCols
  rw [S.row_sum]
  have e : (h.map (fun a => postAt a.1.1 1)).sum =
      ((h.map (fun a => a.1.1)).map (postAt · 1)).sum := by rw [map_map]; rfl
  simp [e]
  apply forall_congr'
  intro c
  erw [First.units_count]
  omega

lemma chain_check : S.chainCols.holds (S.rows h l t) x ↔
    B.Chained (h.map Prod.fst) (l.map Prod.fst) := by
  rw [chainCols,equal_iff,Slots.total_apply,Slots.total_apply,S.row_sum,S.row_sum]
  have g : (l.map fun r => ({r.1} : Multiset B.Place)).sum = l.map Prod.fst := by
    simpa only [map_map,Function.comp_def] using sum_map_singleton (l.map Prod.fst)
  simp only [g,sum_map_zero,add_zero,zero_add,Chained,calls,asks,Slots.total_apply,map_map]
  rfl

end SumProductProof.Second.Stage

end

