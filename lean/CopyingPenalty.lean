import OverlapRule

/- A single integer weight enforces equality both at the new site and throughout the overlap. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

def penalty (I : Type) [Fintype I] (q : ℕ) : ℤ := Fintype.card I * (q:ℤ)^2 + 1

def variance (o : I) (v : I → Fin q) : ℤ :=
  (∑ i, (n (v i))^2) - Fintype.card I * (n (v o))^2

def weight (o : I) (a : Cell I q) : ℤ :=
  penalty I q * (n a.2.2 ^ 2 - n (a.1 o) ^ 2 -
    2 * ((∑ i, n (a.1 i) * n (a.2.1 i)) - Fintype.card I * n (a.1 o) * n (a.2.1 o))) +
    variance o a.2.1

lemma score {a : Cell I q} (o : I) (e : ∀ i, a.1 i = a.1 o) (f : rule o a = 0) :
    weight o a = penalty I q * (n a.2.2-n (a.1 o))^2 + variance o a.2.1 := by
  unfold weight
  have t : (∑ i, n (a.1 i) * n (a.2.1 i)) =
      n (a.1 o) * (∑ i, n (a.2.1 i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [e i]
  rw [t]
  congr 2
  unfold rule difference at f
  linarith only [congrArg (fun r => (2:ℤ) * n (a.1 o) * r) f]

lemma variance_lower (o : I) (v : I → Fin q) : -penalty I q < variance o v := by
  have a : n (v o)^2 ≤ (q:ℤ)^2 := by
    unfold n
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (v o).isLt.le) _
  have b : 0 ≤ ∑ i, n (v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold variance penalty
  linarith only [b,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (Fintype.card I:ℤ))]

lemma variance_eq (o : I) (v : I → Fin q) (e : difference o v = 0) :
    variance o v = ∑ i, (n (v i) - n (v o))^2 := by
  have u (i : I) : (n (v i) - n (v o))^2 = n (v i)^2 + (n (v o))^2 - 2*n (v o)*n (v i) := by ring
  simp only [u,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  unfold difference at e
  rw [sub_eq_zero] at e
  rw [e,variance]
  ring


end
end Ledger.Copy
