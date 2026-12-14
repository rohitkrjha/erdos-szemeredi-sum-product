import CrossingProof.PanelTags
import CrossingProof.LocalChecks

/- Chapter 8. §8.3. A panel certificate comprises a preorder label, four corner labels and two tree sums. This gives polynomial cardinality and hence logarithmic storage. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Classical
namespace SumProductProof.PanelChecker

open Function SumProductProof.Map SumProductProof.Map.Euler
variable {M b : ℕ} {V : Type}
variable (N : NameScheme M) (S : SumScheme M 5)

abbrev alphabet (b : ℕ) := N.alphabet × Tags M b × S.alphabet × S.alphabet

set_option exponentiation.threshold 1250 in
lemma card : Nat.card (alphabet N S b) ≤ (M+b+2)^1000 := by
  let a := M+b+2
  have ha : 2 ≤ a := by omega
  have big : 8*a ≤ a^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right a (Nat.pow_le_pow_left ha 3)
  have room : 8*M ≤ a^4 := by omega
  have f : Nat.card (Option (Fin b)) = b+1 := by simp [Nat.card_eq_fintype_card]
  have small : b+1 ≤ a^1 := by rw [pow_one]; omega
  have sizeTag : Nat.card (Tags M b) ≤ (a^4 * (a^4*a^1))^4 := by
    simp only [Tags,Runs.Label,Nat.card_fun,Nat.card_prod,Nat.card_fin,f,Port]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul room (Nat.mul_le_mul room small)) 4
  have first := N.card.trans (Nat.pow_le_pow_left (show M+2 ≤ a by omega) _)
  have last := S.card.trans (Nat.pow_le_pow_left (show M+5+2 ≤ a^4 by omega) _)
  simp only [alphabet,Nat.card_prod]
  apply (Nat.mul_le_mul first (Nat.mul_le_mul sizeTag (Nat.mul_le_mul last last))).trans
  simp only [← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

variable [NeZero b]
def root (t : Option (Fin b)) := decide (t = some 0)
local notation "Local" => Env (Option (Fin b) × alphabet N S b)
def project (e : Local) : Env (Data M b) :=
  e.map fun x => (x.1,N.name x.2.1,x.2.2.1)

structure Fill (e : Local) : Prop where
  names : N.test (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project N S e)
  lhs : S.test (e.map fun x => x.2.2.2.1) (root e.self.1) (left (project N S e))
  rhs : S.test (e.map fun x => x.2.2.2.2) (root e.self.1) (right (project N S e))

def Accept (e : Local) :=
  Verify (project N S e) ∧ S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1

def loc (G : Map V) (t : V → Option (Fin b)) (c : V → alphabet N S b) (v : V) : Local :=
  G.env (fun x => (t x,c x)) v

lemma root_unique {t : V → Option (Fin b)} (hr : ∃! v, t v = some 0) :
    ∃! v, (root ∘ t) v = true := by simpa [root] using hr

end SumProductProof.PanelChecker

end

