import CrossingProof.StampName

/- Chapter 8. §8.6. Check the header one bit at a time. For each pair of ports only the two record identifiers and port numbers go into the nonuniform table. -/
set_option autoImplicit false
set_option maxHeartbeats 1850000
noncomputable section
open Classical
namespace SumProductProof.First.Library

open Separator Separator.Fast Codec
variable {s : Scale} (B : Library s)

variable {σ : Type} {D : Signals σ} {r : σ → B.Row}

lemma table (h : Narrow B) (v : (tiny B.L.R).Easy (ar s) D 0 (fun t => (r t).2))
    (p : B.L.R → Prop) : Test (ar s) D 1 (fun t => p (r t).2) := by
  simpa only [Nat.mul_zero,Nat.zero_add] using
    v.tableTest ((B.short h).trans (s.B_mono (by decide : 200 ≤ 400))) p

lemma read_bit (h : Narrow B) (v : B.code.Easy (ar s) D 0 r) :
    Bit (ar s) D 1 (fun t => B.L.bit (r t).2) := by
  simpa only [Nat.mul_zero,Nat.zero_add] using
    v.snd.tableBit ((B.short h).trans (s.B_mono (by decide : 200 ≤ 400))) B.L.bit

variable [s.Ample]
lemma reads_easy (h : Narrow B) (v : B.code.Easy (ar s) D 0 r) :
    Test (ar s) D (s.B 10020) (fun t => B.Reads (r t)) := by
  have each (i : Fin s.headLen) :=
    (B.table h (r:=r) v.snd (fun u => B.L.terminal u = some (s.slotH i))).imp
      ((B.read_bit h v).eq (v.fst ((Finite.equivFin _).symm i)))
  refine (Test.all each).mono ?_
  rw [Nat.card_fin]
  have a : s.headLen ≤ s.B 10010 := s.header_len.trans (by polycost s)
  polycost s

abbrev dartCode := (tiny B.L.R).prod Codec.port

lemma port_test (h : Narrow B) {d e : σ → Dart B.L.R}
    (a : B.dartCode.Easy (ar s) D 0 d) (b : B.dartCode.Easy (ar s) D 0 e)
    (p : Dart B.L.R → Dart B.L.R → Prop) : Test (ar s) D 1 (fun t => p (d t) (e t)) := by
  have sh : (B.dartCode.prod B.dartCode).len ≤ ar s := by
    rw [dartCode,len_prod,len_prod,len_port]
    have z := B.short h
    polycost s
  simpa only [Nat.mul_zero,Nat.zero_add] using (a.prod b).tableTest sh (fun z => p z.1 z.2)

end SumProductProof.First.Library

end

