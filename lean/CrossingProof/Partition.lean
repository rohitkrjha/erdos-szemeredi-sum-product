import CrossingProof.AllRounds
import CrossingProof.EulerMinor
import CrossingProof.NameLabels

/- Chapter 8. §8.3. A uniquely certified separator. This version bounds label cardinalities. The circuit realization is given separately. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Function

def scheme (M Q b t : ℕ) (hq : 0 < Q)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 8*a ≤ 2^b) (ht : 100*b ≤ t)
    (hK : 65^t * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M t
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let _ := Fintype.ofFinite V
    exact (certificate G n hn Q hq ha hb ht hK).1
  cut {V} _ G n hn := by
    let _ := Fintype.ofFinite V
    exact (certificate G n hn Q hq ha hb ht hK).2

set_option exponentiation.threshold 8192 in
lemma card (M t : ℕ) : Nat.card (Label M t) ≤ (M+2)^(t+1+8000*t) := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,Nat.card_fin,
    pow_add (M+2),pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (Round.round_card M) _)

set_option exponentiation.threshold 8192 in
def local_partition (M a : ℕ) (ha : 2 ≤ a) : SepScheme M a (a^3510) :=
  scheme M (100*a) (batches a) (rounds a) (by omega) (by omega)
    (enough a) le_rfl (growth ha)

set_option exponentiation.threshold 8192 in
theorem separator (a : ℕ) : ∃ K e : ℕ, 0 < K ∧ ∀ M,
    ∃ S : SepScheme M a K, Nat.card S.alphabet ≤ (M+2)^e := by
  let x := a+2
  have ge : 2 ≤ x := by omega
  refine ⟨x^3510,rounds x+1+8000*rounds x,by positivity,fun M => ?_⟩
  have b : 8*a ≤ 2^batches x := (Nat.mul_le_mul_left _ (Nat.le_add_right a 2)).trans (enough x)
  exact ⟨scheme M (100*x) _ _ (by omega) (by omega) b le_rfl (growth ge),card M (rounds x)⟩

end SumProductProof.Separator

end

