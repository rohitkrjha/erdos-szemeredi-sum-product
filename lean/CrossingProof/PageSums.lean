import CrossingProof.HeaderChain

/- Chapter 8. §8.7. The sums of local header fields are the volume, cardinality and signed shift. The corresponding packet postings reproduce the old coordinates before external inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace SumProductProof.Second.Book.Profile

variable {s : Scale} {B : Book s} (p : B.Profile)

open Multiset
lemma pages_count : p.headers.card + p.lines.card = p.volume := by
  have a := p.pages_card
  rw [p.pages_eq,card_add,card_map,card_map] at a
  exact a

lemma sum_head {Y : Type} [AddCommMonoid Y] (f : B.Mark → Y) :
    (p.headers.map f).sum = ∑ i, f (B.mark (p.key i) (p.item i)) := by
  rw [headers,map_tab,sum_tab]

lemma len_sum : (p.headers.map fun r => ((1:ℤ) + r.1.2.val)).sum = p.volume := by
  rw [p.sum_head,volume,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Nat.cast_add,Nat.cast_one]; rfl

lemma card_sum : (p.headers.map fun r => (r.2.1.val : ℤ)).sum = p.mass := by
  rw [p.sum_head,mass,Nat.cast_sum]
  rfl

lemma header_exp : (p.headers.map fun r => r.2.2.val).sum = p.shift :=
  p.sum_head _

lemma packet_sum :
    (p.lines.map fun r => postAt r.2.1 r.2.2.val).sum = p.totals := by
  rw [lines,First.Library.map_pile,Multiset.sum_sum,totals]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_tab,sum_tab]
  rfl

end SumProductProof.Second.Book.Profile

end

