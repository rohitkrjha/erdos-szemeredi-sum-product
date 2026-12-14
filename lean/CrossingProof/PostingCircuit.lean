import CrossingProof.AllPostings
import CrossingProof.SignedTotals
import CrossingProof.SlotOrder

/- Chapter 8. §8.5. Each local post is a projection, a gate request or a fixed credit. No processor has to guess information needed for these outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 1560000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale} [s.Ample]

variable {σ : Type} {D : Signals σ} {w : ℕ}
    {h : σ → s.Header} {u : σ → Plan s}

lemma easy_post {z : σ → Option s.Header} {p : σ → Packet s}
    (hz : s.headerCodec.option.Easy w D 0 z) (a : (packetCodec s).Easy w D 0 p) (j : Posts s) :
    (letterCodec s).Easy w D (s.B 12000000) (fun t => post (z t) (p t) j) := by
  have e := (easy_payload_iff.mp (easy_packet_iff.mp a).1).2.2.2
  apply easy_letter_iff.mpr
  rcases j with j|j|j
  · have b := e.2.apply j
    exact ⟨b.fst.inl.mono (Nat.zero_le _),b.snd.mono (Nat.zero_le _)⟩
  · exact ⟨.const _,(e.1 j).mono (Nat.zero_le _)⟩
  · exact ⟨(easy_request w hz a j).inr.inr,.const _⟩

lemma easy_raw (a : s.headerCodec.Easy w D 0 h) (b : (planCodec s).Easy w D 0 u) (j : AllPosts s) :
    (letterCodec s).Easy w D (s.B 12000000) (fun t => raw (h t) (u t) j) := by
  rcases j with _|⟨j,t⟩
  · refine easy_letter_iff.mpr ⟨a.fst.inr.inr.mono (Nat.zero_le _),?_⟩
    exact (Easy.ite (easy_bool_iff.mp a.snd.fst).test
      (Easy.const (c:=amtCodec s) (k:=0) credit) (.const (k:=0) Sim.zeroAmt)).mono (s.B_pos _)
  · apply easy_post _ (b.apply j)
    cases j
    · exact a.some
    · exact .const none

lemma easy_letters (a : s.headerCodec.Easy w D 0 h) (b : (planCodec s).Easy w D 0 u) :
    (blockCodec (ch s) (letterCodec s)).Easy w D (s.B 12000000)
      (fun t => letters (h t) (u t)) := by
  apply easy_pi_iff.mpr
  intro j
  by_cases e : j ∈ Set.range (allot s)
  · obtain ⟨i,rfl⟩ := e
    exact (easy_raw a b i).congr (fun t => ((allot s).injective.extend_apply ..).symm)
  · exact (Easy.const ⟨.inr (.inl 0),Sim.zeroAmt⟩).congr
      (fun t => by rw [letters,Function.extend_apply' _ _ j e])

omit [s.Ample] in
lemma easy_ordinary (b : (planCodec s).Easy w D 0 u) :
    (blockCodec (qh s) (packetCodec s)).Easy w D 0 (fun t => ordinary (u t)) :=
  easy_pi_iff.mpr fun j => b.apply (some j)

lemma digits_weight (b : (planCodec s).Easy w D 0 u) :
    Digits w D (s.B peak) (fun t => weight (u t)) := by
  have z (i : Seat s) :=
    (easy_payload_iff.mp (easy_packet_iff.mp (b.apply i)).1).2.2.1.signed_val
  refine (Digits.prod_sign Finset.univ (fun i _ => z i) (fun i _ t => (u t i).body.wt.property)).mono ?_
  rw [Finset.card_univ,← Nat.card_eq_fintype_card]
  have y := seat_bound s
  polycost s

end SumProductProof.Host

end

