import CrossingProof.TreeCircuit
import CrossingProof.HeaderCircuit

/- Chapter 8. §8.3. Compose the block tests and the full sequence of transitions. A single endpoint contains all proposed intermediate labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1420000
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}

lemma roundTest {e} (h : Info S 14 (roundInput M) e) (room : Q ≤ 2^S.b.fuel 0) :
    Query S 43 (fun s => Round.Test Q (e s)) := by
  have heads : Info S 15 ((Codec.fin M).prod (header M))
      (fun s => (e s).map (fun x => (x.2.1,x.2.2.1))) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst,
      fun i => (h.nbr i).snd.fst.prod (h.nbr i).snd.snd.fst,
      fun i => (h.side i).mono (by decide)⟩
  have rows (r : Round.Stat) : Info S 15 ((Codec.fin M).prod (sumRow M))
      (fun s => (e s).map (fun x => (x.2.1,x.2.2.2 r))) :=
    ⟨h.self.snd.fst.prod (h.self.snd.snd.snd.get r),
      fun i => (h.nbr i).snd.fst.prod ((h.nbr i).snd.snd.snd.get r),
      fun i => (h.side i).mono (by decide)⟩
  have atRoot : Query S 17 (fun s => decide ((e s).self.1 = (e s).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by decide)).congr (by simp)
  have agree := Query.all ports fun i => ((heads.nbr i).fst.eq heads.self.fst).imp
    (heads.self.snd.eq (heads.nbr i).snd)
  have checks := Query.all stats fun r => sumTest (mask (rows r)) atRoot (weight heads room r)
  have last := check heads.self.fst heads.self.snd
    (z:=fun s r => (Round.sums M).total ((e s).self.2.2.2 r))
    (fun r => (rows r).self.snd.snd.snd.val) room
  exact agree.and (checks.and last)

lemma test {e} (h : Info S 12 (input M t) e) (room : Q ≤ 2^S.b.fuel 0)
    (time : t ≤ S.b.fuel 0) : Query S 46 (fun s => Separator.Test Q (e s)) := by
  have hist := h.self.snd.fst
  have block (i : Fin t) : Info S 14 (roundInput M)
      (fun s => (e s).map fun x => (x.1,x.2.1 i.castSucc,x.2.2 i)) :=
    ⟨h.self.fst.prod ((hist.get i.castSucc).prod (h.self.snd.snd.get i)),
      fun j => (h.nbr j).fst.prod
        (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i)),
      fun j => (h.side j).mono (by decide)⟩
  have stages := Query.all (show Nat.card (Fin t) ≤ S.b.fuel 0 by simpa using time)
    fun i => (roundTest (block i) room).and ((hist.get i.succ).eq (h.self.snd.snd.get i).fst.fst)
  exact ((hist.get 0).eq h.self.fst).and stages

end SumProductProof.Separator.Fast

end

