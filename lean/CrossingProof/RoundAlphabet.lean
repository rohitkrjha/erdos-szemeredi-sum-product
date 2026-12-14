import CrossingProof.RoundData
import CrossingProof.SumLabels

/- Chapter 8. §8.3. There are two basic statistics and four per reported key. Counting all auxiliary fields bounds a round by 8000 times the name length. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Round

abbrev sums (M) := Parent.sumScheme M 4
abbrev Label (M) := Block.Label (sums M) (Header M) Stat
def merge {M : ℕ} (a : Label M) := a.1.1

def Test {M : ℕ} (Q : ℕ) : Env (Fin M × Fin M × Label M) → Prop :=
  Block.Test (sums M) (system M Q)

def Valid {V : Type} {M : ℕ} (G : Map V) (n p : V → Fin M) (Q) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u,p u,c u)) v)

lemma stat_card : Nat.card Stat = 258 := by
  simp [Stat,DartStat,Trial,Nat.card_eq_fintype_card]

lemma data_card (M : ℕ) : Nat.card (Data M) ≤ (M+2)^3 := by
  simp only [Data,Nat.card_prod,Nat.card_fin]
  rw [show (3:ℕ) = 1+2 from rfl,pow_add,pow_one]
  exact Nat.mul_le_mul (by omega) (by nlinarith)

set_option exponentiation.threshold 8192 in
lemma header_card (M : ℕ) : Nat.card (Header M) ≤ (M+2)^260 := by
  have hd := data_card M
  simp only [Header,Data,Trial,Nat.card_prod,Nat.card_fun,Nat.card_fin] at hd ⊢
  rw [show (260:ℕ) = 1+(3+(64+3*64)) from rfl,pow_add,pow_one,pow_add,pow_add,pow_mul]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul hd
    (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hd _)))

set_option exponentiation.threshold 8192 in
lemma round_card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^8000 := by
  have b : Nat.card (sums M).alphabet ≤ (M+2)^30 := by
    apply (sums M).card.trans
    rw [show (30:ℕ)=3*10 from rfl,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (M^3)]) _
  rw [Nat.card_prod,Nat.card_fun,stat_card,show (8000:ℕ) = 260+30*258 from rfl,
    pow_add,pow_mul]
  exact Nat.mul_le_mul (header_card M) (Nat.pow_le_pow_left b _)

end SumProductProof.Separator.Round

end

