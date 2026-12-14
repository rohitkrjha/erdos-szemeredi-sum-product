import CrossingProof.GatherTiles

/- Chapter 8. §8.7. Balance, roots and bit messages of a union of complete assemblies agree exactly with those of the pages. Conversely every passing multiset is such a union. -/
set_option autoImplicit false
set_option maxHeartbeats 1760000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)


open First.Library
variable {p : B.Profile} (a : S.Pack p)

lemma tiles_bal : Bal S.ports (S.tiles a) := by
  have all (u : Finset p.Used) : Bal S.ports (∑ i ∈ u, (a i).rows.map (S.tile (p.stamp i))) := by
    induction u using Finset.induction_on with
    | empty => simp [Bal,sockets,inBal_zero]
    | insert i u ni ih =>
      rw [Finset.sum_insert ni,Bal,sockets,add_bind]
      refine InBal.add ?_ ih
      change InBal (sockets S.ports _)
      rw [S.painted_ports]
      exact InBal.map (a i).valid.bal _ (fun _ => rfl)
  exact all _

lemma tiles_roots : S.roots (S.tiles a) = p.headers.map Prod.fst := by
  rw [p.stamps,tab_eq_sum,tiles,roots,select_pile,map_pile]
  exact Finset.sum_congr rfl fun i _ => S.roots_map _ _ (a i).valid.roots

lemma tiles_bits : S.replies (S.tiles a) = B.wants p.headers p.lines := by
  rw [p.wants_eq,tiles,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [replies,Slots.total_apply,map_map]
  exact Knit.bit_table _ (a i).valid (B.say (p.stamp i))

lemma tiles_good : S.Local p.headers p.lines (S.tiles a) :=
  ⟨S.tiles_bal a,S.tiles_roots a,S.tiles_bits a⟩

lemma restore {t : Multiset S.Tile} (q : S.Local p.headers p.lines t) :
    ∃ a : S.Pack p, S.tiles a = t := by
  let c : S.Pack p := fun i => ⟨_,S.assembly q i⟩
  refine ⟨c,S.tile_ext ?_⟩
  intro z
  by_cases h : z ∈ Set.range p.stamp
  · obtain ⟨i,rfl⟩ := h
    exact S.tiles_at c i
  rw [S.empty_pile q z h,S.tiles_off c z h]

end SumProductProof.Second.Stage

end

