import CrossingProof.Recipients
import CrossingProof.ShortTable

/- Chapter 8. §8.7. The key is copied directly. The table sees only a short index. If a message is absent the key field is cleared as well. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

variable {a : X → Y}

lemma direct_read (h : y.Easy (fan s) x.src 0 a) (small : y.len ≤ fan s) (f : Y → C) :
    c.Easy (fan s) x.src 1 (fun r => f (a r)) := by
  intro i
  simpa only [Nat.mul_zero,Nat.zero_add] using h.tableBit small (fun z => c.val (f z) i)

lemma key_pair {v : X → C} {u : X → Option D} (h : c.Easy (fan s) x.src 0 v)
    (e : d.option.Easy (fan s) x.src 1 u) :
    (c.prod d).option.Easy (fan s) x.src (fee s 0) (fun r => (u r).map (v r,·)) := by
  have l : 2 ≤ fee s 0 := s.two_B.trans (s.B_mono (by decide))
  rintro (_|(i|i))
  · exact (e.isSome.mono (by omega)).congr (fun r => by dsimp only; cases u r <;> rfl)
  · refine ((Bit.ite e.isSome.test (h i) (Bit.const (k:=0) false)).mono
      (show 1+0+0+1 ≤ fee s 0 from l)).congr ?_
    intro r
    dsimp only
    cases u r <;> rfl
  exact ((e (.inr i)).mono (by omega)).congr (fun r => by dsimp only; cases u r <;> rfl)

lemma with_key {v : X → C} (h : c.Easy (fan s) x.src 0 v)
    (p : y.Easy (fan s) x.src 0 a) (small : y.len ≤ fan s) (f : Y → Option D) :
    PacketList s x (c.prod d) (fun r => item ((f (a r)).map (v r,·))) :=
  PacketList.singleton (key_pair h (direct_read p small f))

end SumProductProof.Second

end

