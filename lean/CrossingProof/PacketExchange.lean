import CrossingProof.FinalCodes
import CrossingProof.SendPackets
import CrossingProof.BranchLists

/- Chapter 8. §8.7. A single comparison of packet lists on the three row types uses a pair of opposite postings for each occupied slot. The identity is pointwise in every coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)

open Codec Soup Columns

variable {C : Type} {c : Codec C}

lemma send_mux {f : B.Mark → Multiset C} {g : B.Line → Multiset C} {d : S.Tile → Multiset C}
    (a : PacketList s B.markCode c f) (b : PacketList s B.lineCode c g)
    (e : PacketList s S.tileCode c d) (rev : Bool) :
    Emit s S.rowCode (bool.prod c) 5 (fun r =>
      if rev then -send C (S.mux f g d r) else send C (S.mux f g d r)) := by
  obtain ⟨u,hu⟩ := ((a.signed rev).choice (b.signed rev)).choice (e.signed rev)
  refine ⟨u,?_⟩
  rintro ((r|r)|r)
  · exact hu (.inl (.inl r))
  · exact hu (.inl (.inr r))
  exact hu (.inr r)

lemma exchange {f f' : B.Mark → Multiset C} {g g' : B.Line → Multiset C}
    {d d' : S.Tile → Multiset C}
    (a : PacketList s B.markCode c f) (b : PacketList s B.lineCode c g)
    (e : PacketList s S.tileCode c d)
    (a' : PacketList s B.markCode c f') (b' : PacketList s B.lineCode c g')
    (e' : PacketList s S.tileCode c d') :
    Emit s S.rowCode (bool.prod c) 6
      (equal s (S.mux f g d) (S.mux f' g' d')).row := by
  have h := (S.send_mux a b e false).add (S.send_mux a' b' e' true)
  simp only [Bool.false_eq_true,ite_true,ite_false] at h
  simp only [equal,plain,sub_eq_add_neg]
  exact h

end SumProductProof.Second.Stage

end

