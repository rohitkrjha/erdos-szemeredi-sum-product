import CrossingProof.TallyCircuit

/- Chapter 8. §8.3. Quantiles, zero-degree conventions, and highest priority among all eligible reported keys. -/
set_option autoImplicit false
set_option maxHeartbeats 1420000
noncomputable section
open Classical
namespace SumProductProof.Separator.Fast

open SumProductProof.Graded
variable {M Q t n : ℕ} {σ : Type} {S : Source σ} {b : Budget}

lemma hit {i x d a z} (hi : Access S 15 (Codec.fin M) i) (hx : Access S 15 (Codec.fin M) x)
    (hd : Amount S 15 d) (ha : Amount S 15 a) (hz : Amount S 15 z) (k : Trial) :
    Query S 22 (fun s => Hit (i s) k (d s) (x s) (a s) (z s)) := by
  have idx := hd.scale (le_trans (show k.val+1 ≤ 64 from k.isLt) (small 64))
  have lo := (ha.scale (small 64)).lt idx
  have up := idx.le ((ha.add hz).scale (small 64))
  have zero := hd.eq (.tiny 0)
  exact ((zero.imp (hx.eq hi)).and (zero.not.imp (lo.and up))).mono (by decide)

lemma check {i a} (hi : Access S 15 (Codec.fin M) i) (h : Access S 15 (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ r, Amount S 15 (fun s => z s r))
    (room : Q ≤ 2^S.b.fuel 0) : Query S 36 (fun s => Round.Check Q (i s) (a s) (z s)) := by
  have d := h.snd.fst
  have names := h.snd.snd.fst
  have cp := h.snd.snd.snd
  have deg := d.snd.val
  have zero := deg.eq (.tiny 0)
  have positions := Query.all trials fun k =>
    hit hi (names.get k) deg (hz (some (Round.less k))) (hz (some (Round.mass k))) k
  have agree := Query.all trials fun k => (zero.imp ((cp.get k).eq d)).and
    (zero.not.imp ((Amount.tiny 0).lt (hz (some (Round.agree k)))))
  have scale : Amount S 1 (fun _ => 64*Q) := (Amount.tiny 64).mul (Amount.const Q room)
  have ok (k : Trial) := ((Amount.tiny 0).lt (hz (some (Round.eligible k)))).and
    ((priority d room).le (scale.mul (hz (some (Round.eligible k)))))
  have stay := (Query.all trials fun k => (ok k).not).and (h.fst.eq hi)
  have ahead (l k : Trial) := earlier (names.get l) (names.get k)
    (priority (cp.get l) room) (priority (cp.get k) room)
  have join := Query.ex trials fun k => (ok k).and ((h.fst.eq (names.get k)).and
    (Query.all trials (fun l => (ok l).imp (ahead l k).not)))
  exact ((d.fst.val.eq (hz none)).and ((deg.eq (hz (some none))).and
    (positions.and (agree.and (stay.or join))))).mono (by decide)

end SumProductProof.Separator.Fast

end

