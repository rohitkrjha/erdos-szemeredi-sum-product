import CrossingProof.SeatBounds

/- Chapter 8. §8.5. Order occupied records first, by their padded binary row label. Break any remaining ties by the full code. A blank is always strictly above any occupied record. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable {s : Scale}

namespace Packet

def rank (p : Packet s) := toLex (p.body.empty,
  toLex ((labelCodec s).encNat p.body.label,(packetCodec s).encNat p))

instance : LinearOrder (Packet s) := LinearOrder.lift' rank fun _ _ h =>
  (packetCodec s).encNat.injective
    (Prod.mk.inj (toLex.injective (Prod.mk.inj (toLex.injective h)).2)).2

lemma empty_last {a b : Packet s} (x : a.body.empty = true) (y : b.body.empty = false) :
    ¬a ≤ b := by
  intro h
  have k : a.body.empty ≤ b.body.empty := Prod.Lex.monotone_fst a.rank b.rank h
  rw [x,y] at k
  exact (by decide : ¬true ≤ false) k

lemma le_iff (a b : Packet s) : a ≤ b ↔
    a.body.empty < b.body.empty ∨ a.body.empty = b.body.empty ∧
      ((labelCodec s).order.lt a.body.label b.body.label ∨
       a.body.label = b.body.label ∧ (packetCodec s).order.le a b) := by
  change a.rank ≤ b.rank ↔ _
  simp only [rank,Prod.Lex.le_iff,ofLex_toLex,EmbeddingLike.apply_eq_iff_eq]
  rfl
end Packet

lemma test_packet_le [s.Ample] {σ : Type} {D : Signals σ} {w : ℕ} {f g : σ → Packet s}
    (a : (packetCodec s).Easy w D 1 f) (b : (packetCodec s).Easy w D 1 g) :
    Test w D (s.B 12000000) (fun t => f t ≤ g t) := by
  obtain ⟨i,j,_⟩ := easy_payload_iff.mp (easy_packet_iff.mp a).1
  obtain ⟨i',j',_⟩ := easy_payload_iff.mp (easy_packet_iff.mp b).1
  have head : Test w D 3 (fun t => (f t).body.empty < (g t).body.empty) :=
    (i.map₂ i' (fun u v => decide (u < v))).test.congr (by simp)
  have tail := (j.order_lt j').or ((j.eq j').and (a.order_le b))
  have x := (fast_packet s w).len_le
  have y := (fast_label s w).len_le
  exact ((head.or ((i.eq i').and tail)).congr fun t => (Packet.le_iff (f t) (g t)).symm).mono
    (by polycost s)

end SumProductProof.Host

end

