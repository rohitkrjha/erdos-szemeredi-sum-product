import CrossingProof.Gates

/- Chapter 8. §8.3. A bit can be read, renamed or obtained by composing derivations. The same bounds hold for predicates. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

variable {σ τ α β I : Type} {S D E : Signals σ} {w k l m : ℕ}

namespace Bit
variable {b a : σ → Bool}

lemma mono (h : Bit w S k b) (e : k ≤ l) : Bit w S l b := Makes.mono h e
lemma widen (h : Bit w S k b) (e : w ≤ l) : Bit l S k b := Makes.widen h e
lemma more (h : Bit w S k b) (e : S ⊆ D) : Bit w D k b := Makes.more h e
lemma input (e : b ∈ S) : Bit w S k b := Makes.refl.bit e
lemma coord (i : I) : Bit w (coords I) k (fun u => u i) := input ⟨i,rfl⟩
lemma const (v : Bool) : Bit w S k (fun _ => v) :=
  Makes.stop (Set.singleton_subset_iff.mpr (.inr ⟨v,rfl⟩))

lemma congr (h : Bit w S k b) (e : ∀ x, b x = a x) : Bit w S k a := (funext e : b = a) ▸ h
lemma after (h : Bit w D k b) (u : Makes w S l D) : Bit w S (l+k) b := u.trans h
lemma test (h : Bit w S k b) : Test w S k (fun x => b x = true) :=
  h.congr (fun x => by simp)
end Bit

namespace Test
variable {P Q : σ → Prop}

lemma mono (h : Test w S k P) (e : k ≤ l) : Test w S l P := Bit.mono h e
lemma widen (h : Test w S k P) (e : w ≤ l) : Test l S k P := Bit.widen h e
lemma more (h : Test w S k P) (e : S ⊆ D) : Test w D k P := Bit.more h e
lemma const (P : Prop) : Test w S k (fun _ => P) := Bit.const _
lemma congr (h : Test w S k P) (e : ∀ x, P x ↔ Q x) : Test w S k Q :=
  (funext (fun x => propext (e x)) : P = Q) ▸ h
lemma after (h : Test w D k P) (u : Makes w S l D) : Test w S (l+k) P := Bit.after h u
lemma bit (h : Test w S k P) [DecidablePred P] : Bit w S k (fun x => decide (P x)) :=
  Bit.congr h fun _ => decide_eq_decide.mpr Iff.rfl
end Test

lemma test_bit_iff {b : σ → Bool} : Test w S k (fun s => b s = true) ↔ Bit w S k b :=
  ⟨fun h => h.bit.congr (by simp),Bit.test⟩

lemma Makes.iUnion [Finite I] {f : I → Signals σ} (h : ∀ i, Makes w S k (f i)) :
    Makes w S (Nat.card I*k) (⋃ i, f i) := by
  let _ := Fintype.ofFinite I
  have g (t : Finset I) : Makes w S (t.card*k) (⋃ i ∈ t, f i) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty]
      exact .stop (Set.empty_subset _)
    | @insert i t hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
      simpa using (h i).union ih
  simpa [Nat.card_eq_fintype_card] using g Finset.univ

lemma Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k (a i)) :
    Makes w S (Nat.card I*k) (Set.range a) := by
  simpa only [Set.iUnion_singleton_eq_range] using Makes.iUnion h

end SumProductProof

end

