import CrossingProof.StageTile

/- Chapter 8. §8.7. For each stamp, pull its entire submultiset back to the corresponding record alphabet. Reattaching the stamp recovers the exact filtered multiset. -/
set_option autoImplicit false
set_option maxHeartbeats 1760000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)


def atStamp (z : B.Stamp) (t : Multiset S.Tile) := t.filter fun r => S.tag r = z

lemma choose_pile (z : B.Stamp) (t : Multiset S.Tile) :
    ∃ v, (v : Multiset (S.lib z).R).map (S.tile z) = S.atStamp z t := by
  obtain ⟨V,_,f,e⟩ := exists_tab (S.atStamp z t)
  have a (i : V) : ∃ r, S.tile z r = f i := by
    have b : f i ∈ S.atStamp z t := e ▸ mem_tab.mpr ⟨i,rfl⟩
    have h := (mem_filter.mp b).2
    change S.tag (f i) = z at h
    subst z
    exact ⟨(f i).2.2,rfl⟩
  choose g hg using a
  exact ⟨tab g,by rw [map_tab,show (fun i => S.tile z (g i)) = f from funext hg,e]⟩

def pile (z : B.Stamp) (t : Multiset S.Tile) := (S.choose_pile z t).choose
lemma pile_eq (z : B.Stamp) (t : Multiset S.Tile) :
    (S.pile z t).map (S.tile z) = S.atStamp z t :=
  (S.choose_pile z t).choose_spec

lemma tile_ext {a b : Multiset S.Tile} (e : ∀ z, S.pile z a = S.pile z b) : a = b := by
  apply Multiset.ext.mpr
  intro r
  have b := congrArg (Multiset.map (S.tile (S.tag r))) (e (S.tag r))
  rw [S.pile_eq,S.pile_eq] at b
  simpa [atStamp,count_filter] using congrArg (Multiset.count r) b

end SumProductProof.Second.Stage

end

