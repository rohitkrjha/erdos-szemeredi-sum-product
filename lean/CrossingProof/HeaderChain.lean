import CrossingProof.UniqueChain
import CrossingProof.ReadPages

/- Chapter 8. §8.7. The header-key test is exactly the condition that each key is used at most once. The genuine pages of every profile pass that test and the packet-chain test. -/
set_option autoImplicit false
set_option maxHeartbeats 1710000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

def HeadersOk (h : Multiset B.Mark) :=
  (h.map fun t => t.1.1).Nodup

def PageChecks (h : Multiset B.Mark) (l : Multiset B.Line) :=
  B.HeadersOk h ∧ B.Chained (h.map Prod.fst) (l.map Prod.fst)

lemma checks_iff (h : Multiset B.Mark) (l : Multiset B.Line) :
    B.PageChecks h l ↔ B.HeadersOk h ∧ l.map Prod.fst = B.paths (h.map Prod.fst) :=
  and_congr_right fun _ => B.chain_iff _ _

namespace Profile
variable {B} (p : B.Profile)

def headers := tab (fun i => B.mark (p.key i) (p.item i))
def lines := ∑ i, tab (B.line (p.key i) (p.item i))

lemma pages_eq : p.pages = p.headers.map Sum.inl + p.lines.map Sum.inr := by
  rw [headers,lines,pages,Finset.sum_add_distrib,map_tab,tab_eq_sum,First.Library.map_pile]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (map_tab ..).symm)

lemma check_pages : B.PageChecks p.headers p.lines := by
  rw [B.checks_iff]
  constructor
  · rw [HeadersOk,headers,map_tab,nodup_tab]
    exact p.distinct
  rw [lines,First.Library.map_pile,headers,map_tab,paths,Slots.total_apply,map_tab,sum_tab]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_tab]
  rfl
end Profile

end SumProductProof.Second.Book

end

