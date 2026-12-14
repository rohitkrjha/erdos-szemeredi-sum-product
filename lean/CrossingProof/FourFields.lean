import CrossingProof.Weights

/- Chapter 8. §8.4. Carry the old tests forward and introduce four new coordinates for old volume, the lower exponent test, low-count cost and updated exponent. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

variable {D : Type}

structure GateOK (G : CostGate D) (S : ℕ) : Prop where
  slope : ∀ i, |G.slope i| ≤ 1
  limit : ∀ i, |G.limit i| ≤ S
  top : G.slope G.τ = 1
  zero : G.limit G.τ = 0

lemma GateOK.nonpos {G : CostGate D} {S : ℕ} (h : GateOK G S) {j : ℤ} {q : D → ℤ}
    (a : G.Accept j q) : G.exponent j q ≤ 0 := by
  rw [CostGate.exponent,add_comm]
  simpa [h.top,h.zero] using a G.τ

inductive Field4
  | vol | neg | low | exponent
  deriving DecidableEq

instance : Fintype Field4 :=
  ⟨{.vol,.neg,.low,.exponent},by intro a; cases a <;> simp⟩

abbrev Extended (D : Type) := D ⊕ Field4
lemma extended_card [Finite D] : Nat.card (Extended D) = Nat.card D + 4 := by
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=Field4)]
  exact congrArg (Nat.card D + ·) (show Fintype.card Field4 = 4 by decide)

def four (old : D → ℤ) (v n l e : ℤ) : Extended D → ℤ
  | .inl d => old d
  | .inr .vol => v
  | .inr .neg => n
  | .inr .low => l
  | .inr .exponent => e

lemma forall_fields (P : Extended D → Prop) :
    (∀ d, P d) ↔ (∀ d, P (.inl d)) ∧ P (.inr .vol) ∧ P (.inr .neg) ∧
      P (.inr .low) ∧ P (.inr .exponent) := by
  refine ⟨fun h => ⟨fun _ => h _,h _,h _,h _,h _⟩,?_⟩
  rintro ⟨f,a,g,b,h⟩ (d|r)
  · exact f d
  cases r <;> assumption

lemma four_bound {A : ℤ} {old : D → ℤ} {v n l e : ℤ} (a : ∀ d, |old d| ≤ A)
    (b : |v| ≤ A) (c : |n| ≤ A) (d : |l| ≤ A) (f : |e| ≤ A) :
    ∀ i, |four old v n l e i| ≤ A := (forall_fields _).mpr ⟨a,b,c,d,f⟩

end SumProductProof.Grammar

end

