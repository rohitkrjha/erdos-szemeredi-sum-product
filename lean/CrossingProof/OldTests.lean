import CrossingProof.PageTests
import CrossingProof.PageSums
import CrossingProof.OnceAtZero

/- Chapter 8. §8.7. Preserve the original coordinate tests and external inputs. The four remaining profile bounds are scalar tests on the header data. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

def old : Columns s S.Row B.A.Coord where
  row := S.mux (fun _ => 0) (fun r => postAt r.2.1 r.2.2.val) (fun _ => 0)
  ext u := B.A.extCharge u.1 u.2
  threshold := B.A.threshold

def onHeaders (f : B.Mark → ℤ) := S.mux f (fun _ => 0) (fun _ => 0)
def lengthCol := cap s (S.onHeaders (fun r => 1+(r.1.2.val:ℤ))) (allowance s)
def countCol := cap s (S.onHeaders (fun r => (r.2.1.val:ℤ))) B.A.cap
def minCol := cap s (S.onHeaders (fun r => -r.2.2.val)) s.D
def maxCol := cap s (S.onHeaders (fun r => r.2.2.val)) 0
def previous :=
  S.lengthCol.plus (S.countCol.plus (S.minCol.plus (S.maxCol.plus S.old)))

variable {p : B.Profile} (a : S.Pack p)


lemma headers_total (f : B.Mark → ℤ) :
    ((S.packet a).map (S.onHeaders f)).sum = (p.headers.map f).sum := by
  rw [packet,onHeaders,S.row_sum,sum_map_zero,sum_map_zero,add_zero,add_zero]

lemma previous_iff (x : s.Input) : S.previous.holds (S.packet a) x ↔ p.Allowed x := by
  have old_eq : S.old.holds (S.packet a) x ↔
      ∀ c, p.totals c + ∑ z, B.A.extCharge z (x z) c ≤ (B.A.threshold c).toNat := by
    unfold holds old packet
    rw [S.row_sum,sum_map_zero,sum_map_zero,zero_add,add_zero,p.packet_sum]
  simp only [previous,Columns.both,lengthCol,countCol,minCol,maxCol,cap_iff,S.headers_total,
    old_eq,p.len_sum,p.card_sum,sum_map_neg,p.header_exp,Int.ofNat_le,neg_le]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.size,h.card,h.lo,h.hi,h.charge⟩⟩

end SumProductProof.Second.Stage

end

