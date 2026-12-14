import CrossingProof.ExactTiles

/- Chapter 8. §8.7. The total vector, the weight product and the row count split over active stamps, with the same costs used by simultaneous compression. -/
set_option autoImplicit false
set_option maxHeartbeats 1760000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)


open First.Library
def charge (r : S.Tile) := (S.lib (S.tag r)).charge r.2.2
def tariff (r : S.Tile) := (S.lib (S.tag r)).wt r.2.2

variable {p : B.Profile} (a : S.Pack p)

def costs := ∑ i, (S.lib (p.stamp i)).cost (a i).rows
def factor := ∏ i, (S.lib (p.stamp i)).weight (a i).rows
def accepts := S.u.costGate.Accept p.shift (S.costs a)
def power := S.u.costGate.exponent p.shift (S.costs a)

lemma rate : ((S.tiles a).map S.charge).sum = S.costs a := by
  rw [tiles,map_pile,Multiset.sum_sum,costs]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_map]; rfl

lemma rate_at (d : S.u.D) :
    ((S.tiles a).map (fun r => S.charge r d)).sum = S.costs a d := by
  rw [← S.rate a,Pi.multiset_sum_apply,map_map]
  rfl

lemma product : ((S.tiles a).map S.tariff).prod = S.factor a := by
  rw [tiles,map_pile,Multiset.prod_sum,factor]
  exact Finset.prod_congr rfl fun _ _ => by rw [map_map]; rfl

lemma records_card : (S.tiles a).card = ∑ i, (a i).rows.card := by
  simp only [tiles,Multiset.card_sum,Multiset.card_map]

end SumProductProof.Second.Stage

end

