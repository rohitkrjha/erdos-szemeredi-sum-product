import CrossingProof.ValidPile

/- Chapter 8. §8.7. Combine one configuration per stamp. Each projection on the combined multiset recovers the corresponding configuration, including the empty projection off the chosen stamps. -/
set_option autoImplicit false
set_option maxHeartbeats 1760000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)


open First.Library
abbrev Pack (p : B.Profile) :=
  ∀ i : p.Used, (S.lib (p.stamp i)).Cfg (p.bits i)
variable {p : B.Profile} (a : S.Pack p)
def tiles := ∑ i : p.Used, (a i).rows.map (S.tile (p.stamp i))

lemma tiles_at (i : p.Used) : S.pile (p.stamp i) (S.tiles a) = (a i).rows := by
  apply map_injective (S.tile_inj _)
  rw [S.pile_eq,atStamp,tiles,select_pile,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact filter_eq_self.mpr (by rintro _ h; obtain ⟨r,_,rfl⟩ := mem_map.mp h; rfl)
  intro j _ e
  apply filter_eq_nil.mpr
  intro r h
  obtain ⟨u,_,rfl⟩ := mem_map.mp h
  exact fun w => e (p.stamp_inj w)

lemma tiles_off (z : B.Stamp) (b : z ∉ Set.range p.stamp) : S.pile z (S.tiles a) = 0 := by
  apply map_injective (S.tile_inj z)
  rw [S.pile_eq,atStamp,tiles,select_pile,map_zero]
  refine Finset.sum_eq_zero fun i _ => filter_eq_nil.mpr ?_
  intro r h
  obtain ⟨u,_,rfl⟩ := mem_map.mp h
  exact fun w => b ⟨i,w⟩

lemma tiles_inj : Function.Injective (S.tiles (p:=p)) := by
  intro u v e
  funext i
  apply Knit.Cfg.ext
  rw [← S.tiles_at u i,e,S.tiles_at]

end SumProductProof.Second.Stage

end

