import CrossingProof.HeaderChain

/- Chapter 8. §8.7. Reindex the terminal positions by header bits and packet bits. A message identifies the key, list length, exact bit position and the bit value. -/
set_option autoImplicit false
set_option maxHeartbeats 1710000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

abbrev Pin := Σ m, Fin (B.terminals m)
abbrev Message := (B.A.Key × B.Pin) × Bool
def say (z : B.Stamp) (i : Fin (B.terminals z.2)) (b : Bool) : B.Message :=
  ((z.1,⟨z.2,i⟩),b)

def headPin (m : Len s) (i : B.headCode.idx) : B.Pin :=
  ⟨m,(B.fieldCode m).pos (.inl i)⟩
def linePin (x : Pos s) (i : B.blockCode.idx) : B.Pin :=
  ⟨x.1,(B.fieldCode x.1).pos (.inr ⟨x.2,i⟩)⟩

def headBit (h : B.Mark) (i : B.headCode.idx) : B.Message :=
  ((h.1.1,B.headPin h.1.2 i),B.headCode.val (h.1.1,h.2) i)
def lineBit (l : B.Line) (i : B.blockCode.idx) : B.Message :=
  ((l.1.1,B.linePin l.1.2 i),B.blockCode.val l.2 i)
def wants (h : Multiset B.Mark) (l : Multiset B.Line) :=
  Slots.total (fun a => tab (B.headBit a)) h + Slots.total (fun a => tab (B.lineBit a)) l

def allBits (k : B.A.Key) (j : B.Job) : Multiset B.Message :=
  tab fun i => B.say (k,j.1) i (B.wordAt (B.field k j) i)

end SumProductProof.Second.Book

end

