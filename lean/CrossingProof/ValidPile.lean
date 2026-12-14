import CrossingProof.StampMessages
import CrossingProof.StampRoot
import CrossingProof.StampBalance

/- Chapter 8. §8.7. The balances force one valid assembly on each active stamp, with the exact word specified by its pages. Inactive stamps carry the empty multiset. -/
set_option autoImplicit false
set_option maxHeartbeats 1760000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)


def offer (r : S.Tile) := (S.lib (S.tag r)).sendBit (B.say (S.tag r)) r.2.2
abbrev replies := Slots.total S.offer

structure Local (h : Multiset B.Mark) (l : Multiset B.Line) (t : Multiset S.Tile) : Prop where
  colors : Bal S.ports t
  anchors : S.roots t = h.map Prod.fst
  bits : S.replies t = B.wants h l

variable {t : Multiset S.Tile} {p : B.Profile}

lemma empty_pile (q : S.Local p.headers p.lines t) (z : B.Stamp) (e : z ∉ Set.range p.stamp) :
    S.pile z t = 0 := by
  apply Knit.empty_if_no_root _ (S.bal_stamp z q.colors)
  rw [← S.root_count,q.anchors,p.stamps,count_eq_zero,mem_tab]
  exact e

lemma assembly (q : S.Local p.headers p.lines t) (i : p.Used) :
    (S.lib (p.stamp i)).Valid (p.bits i) (S.pile (p.stamp i) t) := by
  refine ⟨S.bal_stamp _ q.colors,?_,?_⟩
  · rw [← S.root_count,q.anchors,p.stamps,p.single]
  intro r hr a e
  apply p.requested
  have h : S.tile (p.stamp i) r ∈ (S.pile (p.stamp i) t).map (S.tile (p.stamp i)) :=
    mem_map.mpr ⟨r,hr,rfl⟩
  rw [S.pile_eq] at h
  have g : S.tile (p.stamp i) r ∈ t := (mem_filter.mp h).1
  obtain ⟨v,eq⟩ := exists_cons_of_mem g
  rw [← q.bits,eq,replies,Slots.total_apply,map_cons,sum_cons]
  apply mem_add.mpr ∘ Or.inl
  change _ ∈ (S.lib (p.stamp i)).sendBit (B.say (p.stamp i)) r
  rw [Knit.sendBit,e]
  exact mem_singleton.mpr rfl

end SumProductProof.Second.Stage

end

