import CrossingProof.ReadStamp

/- Chapter 8. §8.6. The test over directions has only ℓ cases. Reversal of cable positions is internal to the short table, without a gate for each possible position. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)

variable [s.Ample] {σ : Type} {D : Signals σ}
lemma link_easy (h : Narrow B) {d e : σ → Dart B.Row}
    (a : (B.code.prod Codec.port).Easy (ar s) D 0 d)
    (b : (B.code.prod Codec.port).Easy (ar s) D 0 e) :
    Test (ar s) D (s.B 20100) (fun t => B.Link (d t) (e t)) := by
  have small := B.port_test h (d:=fun t => B.strip (d t)) (e:=fun t => B.strip (e t))
    (a.fst.snd.prod a.snd) (b.fst.snd.prod b.snd)
  have same := (small B.inner).and (b.fst.fst.eq a.fst.fst)
  have across (i) := (small (fun v w => B.outer v w i)).and
    ((b.fst.fst.fst.eq (s.easy_neighbor a.fst.fst.fst i)).and
      (b.fst.fst.snd.snd.eq a.fst.fst.snd.snd))
  refine (same.or (Test.ex across)).mono ?_
  have x : s.headerCodec.len ≤ s.B 10010 := s.header_len.trans (by polycost s)
  have y : s.pinCodec.len ≤ s.B 10010 := s.pin_len.trans (by polycost s)
  rw [Nat.card_fin,s.pid_len]
  polycost s

lemma check_easy (h : Narrow B) {e : σ → Env B.Row}
    (a : B.code.env.Easy (ar s) D 0 e) :
    Test (ar s) D (s.B 20200) (fun t => B.check (e t)) := by
  have t (i : Port) := B.link_easy h (d:=fun t => ((e t).self,i)) (a.self.prod (.const i)) (a.nbr i)
  refine ((B.reads_easy h a.self).and (Test.all t)).mono ?_
  rw [Nat.card_fin]
  polycost s

end SumProductProof.First.Library

end

