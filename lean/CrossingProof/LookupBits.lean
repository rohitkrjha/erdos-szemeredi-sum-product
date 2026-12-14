import CrossingProof.BasicCodes

/- Chapter 8. §8.5. Finite selectors use an ordinary multiplexer. Lookup in a list of input and previous gate bits requires no high fan-in gate. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

namespace Codec
def tiny (α : Type) [Finite α] : Codec α := (fin _).equiv (Finite.equivFin α)
lemma fast_tiny (α : Type) [Finite α] :
    (tiny α).Fast w ((Nat.clog 2 (Nat.card α) + 3)*3) := (fast_fin _).equiv _
@[simp] lemma len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) :=
  len_fin _
@[simp] lemma len_word (α : Type) [Finite α] : (word α).len = Nat.card α := rfl
lemma test_all_fin {n : ℕ} {P : Fin n → σ → Prop} (h : ∀ i, Test w S k (P i)) :
    Test w S (n*(k+1)) (fun t => ∀ i, P i t) := by
  simpa only [Nat.card_fin] using Test.all h
lemma fast_pi_fin {n : ℕ} {A : Fin n → Type} {c : ∀ i, Codec (A i)} (h : ∀ i, (c i).Fast w k) :
    (pi c).Fast w (n*(k+1)) := by simpa only [Nat.card_fin] using Fast.pi h
lemma fast_word_fin (n : ℕ) : (word (Fin n)).Fast w n := by
  simpa only [Nat.card_fin] using fast_word (w:=w) (Fin n)
end Codec

variable [Finite I] {c : Codec I} {i : σ → I}
lemma Bit.lookup {a : I → σ → Bool} (e : c.Easy w S k i) (h : ∀ j, Bit w S l (a j)) :
    Bit w S (Nat.card I*(c.len*(k+2)+l+2)) (fun t => a (i t) t) := by
  apply test_bit_iff.mp
  refine (Test.ex (fun j => (e.eq_const j).and (h j).test)).congr ?_
  intro t
  simp

lemma Test.lookup {a : I → σ → Prop} (e : c.Easy w S k i) (h : ∀ j, Test w S l (a j)) :
    Test w S (Nat.card I*(c.len*(k+2)+l+2)) (fun t => a (i t) t) :=
  Bit.lookup e (a:=fun j t => decide (a j t)) h

lemma Codec.Easy.lookup {d : Codec α} {a : I → σ → α}
    (e : c.Easy w S k i) (h : ∀ j, d.Easy w S l (a j)) :
    d.Easy w S (Nat.card I*(c.len*(k+2)+l+2)) (fun t => a (i t) t) :=
  fun u => Bit.lookup e (a:=fun j t => d.val (a j t) u) (fun j => h j u)

end SumProductProof

end

