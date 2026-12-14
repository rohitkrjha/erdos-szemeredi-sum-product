import CrossingProof.FinalSoup

/- Chapter 8. §8.7. Acceptance gives the row cap and exponent range without losing any terms. Original profile constraints and the shared compression tests are both required. -/
set_option autoImplicit false
set_option maxHeartbeats 1760000
noncomputable section
open Classical
namespace SumProductProof.Second.Stage

open Multiset Book
variable {s : Scale} {B : Book s} (S : Stage B)


variable {p : B.Profile} {x : s.Input} (a : S.Pack p) [s.Ample]
lemma valid_iff : S.output.Valid x (S.packet a) ↔ p.Allowed x ∧ S.accepts a := by
  refine ⟨fun e => (S.checks a x).mp e.charges,fun e => ?_⟩
  obtain ⟨cnt,lo,hi⟩ := S.u.bounds p.len (B.ports (x:=x) ⟨p,e.1⟩) p.bits p.shift e.1.hi a e.2
  have r : S.output.exponent (S.packet a) = S.power a := S.exponent_eq a
  refine ⟨?_,by rw [r]; exact lo,by rw [r]; exact hi,(S.checks a x).mpr e⟩
  rw [S.packet_card]
  exact (Nat.add_le_add e.1.size cnt).trans (size_room s)

omit [s.Ample] in
lemma profile_identified {q : B.Profile} (b : S.Pack q) (e : S.packet a = S.packet b) : p = q := by
  have eq : p.pages.map (@Sum.inl B.Page S.Tile) + (S.tiles a).map Sum.inr =
      q.pages.map Sum.inl + (S.tiles b).map Sum.inr := by
    rw [p.pages_eq,q.pages_eq]
    exact e
  exact Profile.pages_inj (unique_two eq).1

omit [s.Ample] in
lemma packet_inj : Function.Injective (S.packet (p:=p)) :=
  fun _ _ h => S.tiles_inj (unique_two h).2

end SumProductProof.Second.Stage

end

