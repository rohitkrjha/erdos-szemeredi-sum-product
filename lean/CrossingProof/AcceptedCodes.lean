import CrossingProof.RecordFields

/- Chapter 8. §8.4. Number the possible blocks and pad to a common width. Acceptance is a Boolean table and every accepted string has exactly one preimage. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

variable {b : ℕ} {D : Type} {L : Kit b D} {c Z u w : ℕ}

def bin {X : Type} [Finite X] (h : Nat.card X ≤ 2^w) : X ↪ (Fin w → Bool) := by
  have n : Nat.card X ≤ Nat.card (Fin w → Bool) := by simpa [Nat.card_fun] using h
  exact (Finite.equivFin _).toEmbedding.trans
    ((Fin.castLEEmb n).trans (Finite.equivFin _).symm.toEmbedding)

structure Encoded (L : Kit b D) (c Z u w : ℕ) where
  f : Fields L c Z u
  bits : Block b D c Z u ↪ (Fin w → Bool)

namespace Encoded
variable (a : Encoded L c Z u w)
def encode : L.R ↪ (Fin w → Bool) := (Function.Embedding.mk _ a.f.block_injective).trans a.bits
def allowed (z : Fin w → Bool) : Bool := decide (z ∈ Set.range a.encode)
lemma allowed_iff (z : Fin w → Bool) : a.allowed z = true ↔ ∃! r, a.encode r = z := by
  rw [allowed,decide_eq_true_eq]
  constructor
  · rintro ⟨r,rfl⟩
    exact ⟨r,rfl,fun s e => a.encode.injective e⟩
  exact fun h => h.exists
end Encoded

lemma encode_sharp {s : Scale} {z t : ℕ} {A : Type} {b : A → ℕ} {S : ∀ a, Slab (b a)}
    {g : Compression s z t S} (h : g.Sharp c) (a : A)
    (room : Nat.card (Block (b a) g.D c (s.B c) (s.B (t+22))) ≤ 2^w) :
    Nonempty (Encoded (g.kit a) c (s.B c) (s.B (t+22)) w) := by
  let _ := (g.tiny a).finiteKey
  exact ⟨⟨⟨(Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (h.records a)),
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (h.keys a)),
    h.levels a,h.charge a⟩,bin room⟩⟩

end SumProductProof.Grammar

end

