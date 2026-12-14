import CrossingProof.TilePile

/- Chapter 8. §8.7. Filter by requiring the stamp at both ends of a color. This condition is invariant under reversal, so global balance implies exact balance inside each record alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1760000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)


def atColor (z : B.Stamp) (d : Socket S.Color) := S.ink d.1 = z ∧ S.ink d.2 = z

lemma filter_ports (z : B.Stamp) (t : Multiset S.Tile) :
    (sockets S.ports t).filter (S.atColor z) = sockets S.ports (S.atStamp z t) := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons r t ih =>
    have share (d) (h : d ∈ tab (S.ports r)) : S.atColor z d ↔ S.tag r = z := by
      obtain ⟨i,rfl⟩ := mem_tab.mp h
      exact ⟨And.left,fun e => ⟨e,e⟩⟩
    unfold sockets at ih ⊢
    rw [cons_bind,filter_add,ih]
    unfold atStamp
    rw [filter_cons]
    split
    · rename_i e
      rw [singleton_add,cons_bind,filter_eq_self.mpr (fun _ h => (share _ h).mpr e)]
    · rename_i e
      rw [filter_eq_nil.mpr (fun _ h d => e ((share _ h).mp d)),zero_add,zero_add]

lemma painted_ports (z : B.Stamp) (t : Multiset (S.lib z).R) :
    sockets S.ports (t.map (S.tile z)) = (sockets (S.lib z).sock t).map (S.both z) := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons r t ih =>
    unfold sockets at ih ⊢
    rw [map_cons,cons_bind,cons_bind,map_add,map_tab,ih]
    rfl

lemma bal_stamp (z : B.Stamp) {t : Multiset S.Tile} (b : Bal S.ports t) :
    Bal (S.lib z).sock (S.pile z t) := by
  have e := InBal.filter b (S.atColor z) (fun _ => and_comm)
  rw [S.filter_ports,← S.pile_eq,S.painted_ports] at e
  exact (inBal_map (S.both z) (fun _ => rfl) (S.both_inj z)).mp e

end SumProductProof.Second.Stage

end

