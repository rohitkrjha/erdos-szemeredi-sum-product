import CrossingProof.PageTests
import CrossingProof.TileSums
import CrossingProof.OnceAtZero
import CrossingProof.PageSums

/- Chapter 8. §8.7. Each header contributes its share of the shift to every affine test, with the slope supplied by the common compression. The limit is paid only once. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Columns

def prices (r : B.Mark) (d : S.u.D) := S.u.costGate.slope d * r.2.2.val
def bill : Columns s S.Row S.u.D :=
  bound s (S.mux S.prices (fun _ => 0) S.charge) S.u.costGate.limit

variable {p : B.Profile} (a : S.Pack p)

lemma sum_prices (d : S.u.D) :
    (p.headers.map S.prices).sum d = S.u.costGate.slope d * p.shift := by
  rw [Pi.multiset_sum_apply,Multiset.map_map,p.sum_head,Profile.shift,Finset.mul_sum]
  rfl

lemma bill_iff (x : s.Input) : S.bill.holds (S.packet a) x ↔ S.accepts a := by
  rw [bill,bound_iff,packet,S.row_sum,sum_map_zero,add_zero,S.rate]
  unfold accepts CostGate.Accept
  refine forall_congr' fun d => ?_
  rw [Pi.add_apply,S.sum_prices,add_comm]

def exponent := S.mux (fun r => r.2.2.val) (fun _ => 0)
  (fun r => S.charge r S.u.costGate.τ)

def weight := S.mux (fun _ => (1:ℤ)) (fun _ => 1) S.tariff

lemma wlimit (r : S.Row) : |S.weight r| ≤ 1 := by
  rcases r with (h|l)|t
  · exact (abs_one : |(1:ℤ)| = 1).le
  · exact (abs_one : |(1:ℤ)| = 1).le
  · exact (S.lib (S.tag t)).cheap _

lemma exponent_eq : ((S.packet a).map S.exponent).sum = S.power a := by
  rw [packet,exponent,S.row_sum,sum_map_zero,add_zero,p.header_exp,S.rate_at]
  rfl

lemma weight_eq : ((S.packet a).map S.weight).prod = S.factor a := by
  have r : ((S.packet a).map S.weight).prod =
      (p.headers.map fun _ => (1:ℤ)).prod * (p.lines.map fun _ => (1:ℤ)).prod *
        ((S.tiles a).map S.tariff).prod :=
    by
      rw [packet,rows,map_add,map_map,map_map,map_add,map_map,map_map,prod_add,prod_add]
      rfl
  rw [r,S.product]
  simp

end SumProductProof.Second.Stage

end

