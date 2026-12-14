import CrossingProof.RoundCode

/- Chapter 8. §8.3. Counters by port, including comparisons of claimed priorities with local data and the indicator of an eligible center. -/
set_option autoImplicit false
set_option maxHeartbeats 1420000
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}

lemma priority {a} (h : Access S 15 (data M) a) (room : Q ≤ 2^S.b.fuel 0) :
    Amount S 17 (fun s => Round.priority Q (a s)) :=
  (h.snd.val.scale room).add h.fst.val

lemma earlier {i j a b} (hi : Access S 15 (Codec.fin M) i) (hj : Access S 15 (Codec.fin M) j)
    (ha : Amount S 17 a) (hb : Amount S 17 b) :
    Query S 21 (fun s => Before (i s) (j s) (a s) (b s)) :=
  (hb.lt ha).or ((ha.eq hb).and (hi.val.lt hj.val))

lemma counts {i a j b} (hi : Access S 15 (Codec.fin M) i) (ha : Access S 15 (header M) a)
    (hj : Access S 15 (Codec.fin M) j) (hb : Access S 15 (header M) b)
    (room : Q ≤ 2^S.b.fuel 0) (r : Round.DartStat) :
    Query S 23 (fun s => Round.counts Q (i s) (a s) (j s) (b s) r) := by
  have names := ha.snd.snd.fst
  have samples := ha.snd.snd.snd
  rcases r with _ | (k | k | k | k)
  · exact (Query.const True).mono (by decide)
  · exact (hj.val.lt (names.get k).val).mono (by decide)
  · exact (hj.eq (names.get k)).mono (by decide)
  · exact ((hj.eq (names.get k)).and ((samples.get k).eq hb.snd.fst)).mono (by decide)
  · have first := earlier hj hi (priority hb.snd.fst room) (priority ha.snd.fst room)
    exact (hj.eq (names.get k)).and (first.and (hb.fst.eq hj))

lemma weight {e} (h : Info S 15 ((Codec.fin M).prod (header M)) e)
    (room : Q ≤ 2^S.b.fuel 0) (r : Round.Stat) :
    Amount S 35 (fun s => Round.weight Q (e s) r) := by
  cases r with
  | none => exact (Amount.tiny 1).mono (by decide)
  | some r =>
    have term (i) := (h.self.fst.eq (h.nbr i).fst).not.and
      (counts h.self.fst h.self.snd (h.nbr i).fst (h.nbr i).snd room r)
    have a := add4 fun i => Amount.ite (term i) (.tiny 1) (.tiny 0)
    exact a.mono (by decide)

end SumProductProof.Separator.Fast

end

