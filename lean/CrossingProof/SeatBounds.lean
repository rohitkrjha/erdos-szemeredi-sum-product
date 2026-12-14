import CrossingProof.SeatFormat

/- Chapter 8. §8.5. All the data for one test fit within the memory format. Individual amounts have ℓ^100 magnitude bits. One packet including its whole script needs fewer than ℓ^1110 bits. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec

variable (s : Scale) [s.Ample] (w : ℕ)

omit [s.Ample] in
lemma fast_label : (labelCodec s).Fast w (span s) := fast_word_fin _
lemma fast_box : (boxCodec s).Fast w (s.B 1000010) :=
  (fast_bool.prod (fast_label s w)).mono (by polycost s)
lemma fast_amt : (amtCodec s).Fast w (s.B 1000010) :=
  (fast_signed _).mono (by polycost s)
lemma fast_addr : (addrCodec s).Fast w (s.B 1000030) := by
  refine ((fast_box s w).sum ((fast_fin 3).sum s.fast_pidCodec)).mono ?_
  rw [show Nat.clog 2 3 = 2 by decide]
  polycost s
lemma fast_notes : (notesCodec s).Fast w (s.B 2000030) :=
  (fast_pi_fin (fun _ => (fast_box s w).prod (fast_amt s w))).mono (by polycost s)
lemma fast_payload : (payloadCodec s).Fast w (s.B 2000100) := by
  have a := fast_pi_fin (n:=3) (fun _ => fast_amt s w)
  refine ((fast_bool.prod ((fast_label s w).prod ((fast_signed 0).prod
    (a.prod (fast_notes s w))))).equiv (payloadEquiv s)).mono ?_
  polycost s
lemma fast_data : (dataCodec s).Fast w (s.B 3000000) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by polycost s)

lemma data_card : Nat.card (dataCodec s).idx ≤ s.B 3000000 := (fast_data s 0).len_le
lemma width_le : (CircuitBook.reqCode (dataCodec s).idx (testBudget s) (arityGate s)).len ≤ s.L :=
  width_bound (data_card s)
lemma fast_script : (scriptCodec s).Fast w (s.B 11000000) := control_size (data_card s) w
lemma fast_packet : (packetCodec s).Fast w (s.B 11100000) :=
  (((fast_payload s w).prod (fast_script s w)).equiv _).mono (by polycost s)

variable {s}
def request (h : Option s.Header) (p : Packet s) (j : Fin (requests s)) : s.pid :=
  CircuitBook.address (c:=dataCodec s) (width_le s) (h,p.body) p.script j

def Allowed (x : s.Input) (h : Option s.Header) (p : Packet s) :=
  ∀ j, x (request h p j) = true

lemma easy_request {σ : Type} {D : Signals σ} {h : σ → Option s.Header} {p : σ → Packet s}
    (a : s.headerCodec.option.Easy w D 0 h) (b : (packetCodec s).Easy w D 0 p)
    (j : Fin (requests s)) :
    s.pidCodec.Easy w D (s.B 12000000) (fun t => request (h t) (p t) j) := by
  obtain ⟨u,v⟩ := easy_packet_iff.mp b
  refine (CircuitBook.easy_address (c:=dataCodec s) (width_le s) (a.prod u) v j).mono ?_
  have i := link_bound (data_card s)
  have d := link_width (data_card s)
  polycost s

end SumProductProof.Host

end

