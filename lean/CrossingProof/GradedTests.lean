import CrossingProof.GateBudget

/- Chapter 8. §8.3. The grade of a formula depends on its nesting depth. A finite quantifier costs one grade when its domain fits the base. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Graded

variable {σ α β I : Type} {b : Budget} {S : Source σ} {n m l k : ℕ}
variable {c : Codec α} {d : Codec β} {P Q : σ → Prop}

namespace Query
lemma const (p : Prop) : Query S 0 (fun _ => p) := ⟨.const p⟩
lemma mono (h : Query S n P) (e : n ≤ m) : Query S m P := ⟨h.test.mono (S.b.mono e)⟩
lemma congr (h : Query S n P) (e : ∀ s, P s ↔ Q s) : Query S n Q := ⟨h.test.congr e⟩
lemma not (h : Query S n P) : Query S (n+1) (fun s => ¬P s) :=
  ⟨h.test.not.mono (by have := S.b.big n; have := S.b.jump n; omega)⟩

lemma and (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∧ Q s) :=
  ⟨(h.test.and g.test).mono (S.b.add_two ..)⟩
lemma or (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∨ Q s) :=
  ⟨(h.test.or g.test).mono (S.b.add_two ..)⟩
lemma imp (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s → Q s) :=
  ⟨(h.test.imp g.test).mono (S.b.add_two ..)⟩
lemma iff (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ↔ Q s) :=
  ⟨(h.test.iff g.test).mono (S.b.add_two ..)⟩
variable [Finite I] {f : I → σ → Prop}
lemma all (a : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (f i)) :
    Query S (n+1) (fun s => ∀ i, f i s) :=
  ⟨(Test.all (fun i => (h i).test)).mono (S.b.repeats n a)⟩
lemma ex (a : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (f i)) :
    Query S (n+1) (fun s => ∃ i, f i s) :=
  ⟨(Test.ex (fun i => (h i).test)).mono (S.b.repeats n a)⟩
end Query

namespace Recognize
lemma mono (h : Recognize b n c) (e : n ≤ m) : Recognize b m c :=
  ⟨h.fast.mono (b.mono e)⟩
lemma prod (h : Recognize b n c) (g : Recognize b m d) :
    Recognize b (max n m + 1) (c.prod d) := ⟨(h.fast.prod g.fast).mono (b.add_two ..)⟩
lemma array [Finite I] (h : Recognize b n c) (a : Nat.card I ≤ b.fuel 0) :
    Recognize b (n+1) (Codec.pi (fun _ : I => c)) :=
  ⟨(Codec.Fast.pi (fun _ => h.fast)).mono (b.repeats n a)⟩
end Recognize

end SumProductProof.Graded

end

