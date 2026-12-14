import CrossingProof.Weights
import CrossingProof.RootBits

/- Chapter 8. §8.4. Separate the volume bound from additive acceptance. Every record has volume at least one, and every graph has at least one terminal. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar

lemma card_semidirect {X : Type} [Finite X] {Y : X → Type} [∀ i, Finite (Y i)]
    {m n : ℕ} (a : Nat.card X ≤ m) (g : ∀ i, Nat.card (Y i) ≤ n) :
    Nat.card (Sigma Y) ≤ m*n := by
  let _ := Fintype.ofFinite X
  rw [Nat.card_sigma]
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => g i)).trans
    (by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right n a)

variable {I D : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
variable {L : ∀ i, Knit (b i) D}

def volume (q : ℕ) (c : ∀ i, (L i).Cfg (x i)) := ∑ i, (L i).mass q (c i).rows
def bill (c : ∀ i, (L i).Cfg (x i)) := ∑ i, (L i).cost (c i).rows

lemma size_le_volume {q : ℕ} (hq : 0 < q) (c : ∀ i, (L i).Cfg (x i)) :
    ∑ i, (c i).rows.card ≤ volume q c := Finset.sum_le_sum fun i _ =>
  Knit.card_le_mass (L:=L i) hq _

def Budgeted (U : ∀ i, Kit (b i) D) (G : CostGate D) (x : ∀ i, Fin (b i) → Bool) (j : ℤ)
    (q N : ℕ) (P : ℤ → Prop) :=
  ∀ c : ∀ i, (U i).Cfg (x i), G.Accept j (bill c) →
    volume q c ≤ N ∧ P (G.exponent j (bill c))

lemma card_le_terms (hb : ∀ i, 0 < b i) : Fintype.card I ≤ ∑ i, b i := by
  simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ => show 1 ≤ b i from hb i

end SumProductProof.Grammar

end

