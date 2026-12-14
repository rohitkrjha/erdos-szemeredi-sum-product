import CrossingProof.TilePile
import CrossingProof.TerminalFacts

/- Chapter 8. §8.7. The multiplicity of a root stamp is the local root count. If no corresponding header was issued, a balanced collection has no record at that stamp. -/
set_option autoImplicit false
set_option maxHeartbeats 1760000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)


def initial (r : S.Tile) :=
  (S.lib (S.tag r)).terminal r.2.2 = some ⟨0,(S.lib (S.tag r)).pos⟩

def roots (t : Multiset S.Tile) := (t.filter S.initial).map S.tag

lemma local_count (z : B.Stamp) (m : Multiset (S.lib z).R) :
    ((m.map (S.tile z)).filter S.initial).card = (S.lib z).roots m := by
  rw [filter_map,card_map,Knit.roots,count_map]
  exact congrArg Multiset.card (filter_congr fun _ _ => eq_comm)

lemma root_count (z : B.Stamp) (t : Multiset S.Tile) :
    (S.roots t).count z = (S.lib z).roots (S.pile z t) := by
  rw [← S.local_count,S.pile_eq,roots,count_map,atStamp,filter_filter,filter_filter]
  exact congrArg Multiset.card (filter_congr fun _ _ => by simp only [eq_comm (a:=z), and_comm])

lemma roots_map (z : B.Stamp) (m : Multiset (S.lib z).R)
    (h : (S.lib z).roots m = 1) : S.roots (m.map (S.tile z)) = {z} := by
  have e := (S.local_count z m).trans h
  rw [filter_map,card_map] at e
  rw [roots,filter_map,map_map]
  change (m.filter (S.initial ∘ S.tile z)).map (fun _ => z) = _
  simp only [Function.comp_def] at e
  simp [e]

end SumProductProof.Second.Stage

end

