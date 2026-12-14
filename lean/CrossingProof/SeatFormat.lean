import CrossingProof.QueryBudget
import CrossingProof.TaggedWords
import CrossingProof.WordOrdering

/- Chapter 8. §8.5. A seat stores a padded row, its sign, three global checks, its ordinary postings and the script for one execution. Exterior and ordinary checks use the same record layout. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.Host

open Codec
variable (s : Scale)

abbrev span := Soup.fields s
abbrev Weight := Signed 0
abbrev Label := Fin (span s) → Bool
abbrev Box := Bool × Label s
abbrev Amt := Signed (span s)
abbrev Notes := Fin (arity s) → Box s × Amt s
abbrev Addr := Box s ⊕ (Fin 3 ⊕ s.pid)
abbrev labelCodec : Codec (Label s) := word _
abbrev boxCodec : Codec (Box s) := bool.prod (labelCodec s)
abbrev amtCodec : Codec (Amt s) := signed _
abbrev notesCodec : Codec (Notes s) := pi fun _ => (boxCodec s).prod (amtCodec s)
abbrev addrCodec : Codec (Addr s) := (boxCodec s).sum ((fin 3).sum s.pidCodec)

structure Payload where
  empty : Bool
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s

def payloadEquiv : Payload s ≃ Bool × Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.empty,a.label,a.wt,a.special,a.notes)
  invFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev payloadCodec : Codec (Payload s) :=
  (Codec.bool.prod ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ : Fin 3 => amtCodec s).prod (notesCodec s))))).equiv (payloadEquiv s)

abbrev Data := Option s.Header × Payload s
abbrev dataCodec : Codec (Data s) := s.headerCodec.option.prod (payloadCodec s)
abbrev Script := CircuitBook.Script (dataCodec s).idx (testBudget s) (arityGate s)
abbrev scriptCodec : Codec (Script s) := CircuitBook.scriptCode _ _ _

structure Packet where
  body : Payload s
  script : Script s

def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun a := (a.body,a.script)
  invFun a := ⟨a.1,a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)

instance : Finite (Packet s) := (packetCodec s).finite_dom

lemma wt_abs (a : Weight) : |a.val| ≤ 1 := by
  have h := a.property
  rw [abs_le]
  omega

variable {s} {σ : Type} {w k : ℕ} {S : Signals σ}

lemma easy_payload_iff {a : σ → Payload s} :
    (payloadCodec s).Easy w S k a ↔
    Bit w S k (fun t => (a t).empty) ∧
    (labelCodec s).Easy w S k (fun t => (a t).label) ∧
    (signed 0).Easy w S k (fun t => (a t).wt) ∧
    (∀ j, (amtCodec s).Easy w S k (fun t => (a t).special j)) ∧
    (notesCodec s).Easy w S k (fun t => (a t).notes) := by
  rw [payloadCodec,easy_equiv_iff,easy_prod_iff,easy_bool_iff,easy_prod_iff,easy_prod_iff,
    easy_prod_iff,easy_pi_iff]
  rfl

lemma easy_packet_iff {a : σ → Packet s} :
    (packetCodec s).Easy w S k a ↔ (payloadCodec s).Easy w S k (fun t => (a t).body) ∧
      (scriptCodec s).Easy w S k (fun t => (a t).script) := easy_prod_iff

end SumProductProof.Host

end

