import CrossingProof.PanelFamily
import CrossingProof.StampedFibers

/- Chapter 8. §8.6. The processor and panel record names are jointly injective. All header tests hold on this tabulation. An actual cable port is characterized by its local label. -/
set_option autoImplicit false
set_option maxHeartbeats 1510000
noncomputable section
open Classical
namespace SumProductProof.First.Library.Pages

open Map
variable {s : Scale} {B : Library s} {x : s.Input} {t : B.Job x} (P : B.Pages t)

def row (u : Sigma P.V) : B.Row := (head x t.1 u.1,P.face u.1 u.2)

lemma row_tab : Multiset.tab P.row = B.rows t := by
  rw [Multiset.tab_sigma,Multiset.sum_tab,rows]
  exact Finset.sum_congr rfl fun p _ => by rw [← P.tab,Multiset.map_tab]; rfl

lemma inject : Function.Injective P.row := by
  rintro ⟨p,u⟩ ⟨q,v⟩ e
  have hp : p = q := congrArg (fun r => r.1.1) e
  subst q
  have ht : u = v := (t.2 p).valid.inj (P.tab p) (congrArg Prod.snd e)
  rw [ht]

lemma shows (p u i) (h : B.L.terminal (P.face p u) = some i) :
    B.L.bit (P.face p u) = s.words x t.1 p i := by
  have val := (t.2 p).valid.exposes
  rw [← P.tab,Knit.exposes_tab] at val
  exact val u i h

lemma read (u) : B.Reads (P.row u) := by
  intro i h
  rw [row]
  exact (P.shows u.1 u.2 _ h).trans (s.at_head _ i)

lemma at_wire (p d a j) :
    B.wire (onDart (P.face p) d) a j ↔ d = P.plug p (a,j) := by
  constructor
  · rintro ⟨z,h⟩
    exact Prod.ext ((P.disk p).eq_root h) z
  rintro rfl
  exact ⟨rfl,(P.disk p).terminal_root _⟩

lemma bit (p a j) :
    B.L.bit (P.face p (P.plug p (a,j)).1) = t.1.2.val p a j :=
  (P.shows _ _ _ ((P.disk p).terminal_root _)).trans (s.at_socket _ _ _)

end SumProductProof.First.Library.Pages

end

