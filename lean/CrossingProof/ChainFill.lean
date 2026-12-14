import CrossingProof.HeaderChain

/- Chapter 8. §8.7. Line multiplicities give a complete table of packet values at the positions of the headers. Lift a tabulation of the indices to the actual multiset of lines. -/
set_option autoImplicit false
set_option maxHeartbeats 1710000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

variable {I : Type} [Fintype I] (f : I → B.Mark)
abbrev Span := Σ i, Fin (f i).1.2.val

def numbered (d : B.Span f) := B.site (f d.1).1.1 (f d.1).1.2 d.2

lemma paths_tab :
    B.paths ((tab f).map Prod.fst) = tab (B.numbered f) := by
  rw [map_tab,paths,Slots.total_apply,map_tab,sum_tab,tab_eq_sum,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ => tab_eq_sum _

def blockLines (w : ∀ i, B.Vec (f i).1.2) :=
  ∑ i, tab (fun j : Fin (f i).1.2.val => (B.site (f i).1.1 (f i).1.2 j,w i j))

lemma fill_chain (l : Multiset B.Line) (e : B.PageChecks (tab f) l) :
    ∃ w, B.blockLines f w = l := by
  have a := ((B.checks_iff _ _).mp e).2.trans (B.paths_tab f)
  obtain ⟨v,eq,place⟩ := exists_tab_of_map_eq a
  refine ⟨fun i j => (v ⟨i,j⟩).2,?_⟩
  rw [← eq,blockLines,tab_eq_sum v,Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tab_eq_sum]
  refine Finset.sum_congr rfl (fun j _ => congrArg (fun r => ({r} : Multiset B.Line)) ?_)
  exact Prod.ext (place ⟨i,j⟩).symm rfl

end SumProductProof.Second.Book

end

