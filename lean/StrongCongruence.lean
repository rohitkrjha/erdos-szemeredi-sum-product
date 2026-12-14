import WordParts

/- Amplify one congruence before estimating its real size. In each
word put all powers of the modulus on the first letter. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} {B : Board S X} {D : Finset S} {H : Book S}
  {m n : ℕ} {x y : X → ℤ} {a b g h : ℝ}

lemma divisibility (hi : ∀ z, (m:ℤ) ∣ x z - y z) (n : ℕ) :
    ∀ z, ((m^n:ℕ):ℤ) ∣ early (x-y) y (2*n) (1/2) z := by
  intro z
  rw [early,Finset.sum_apply,Nat.cast_pow]
  refine Finset.dvd_sum fun u hu => ?_
  have hc := (Finset.mem_filter.mp hu).2
  push_cast at hc
  have hn : counts u ≤ n := by
    exact_mod_cast (by linarith : (counts u:ℝ) ≤ n)
  have hs : n ≤ ∑ i, (if u i then 0 else 1 : ℕ) := by
    have he : counts u + ∑ i, (if u i then 0 else 1 : ℕ) = 2*n := by
      rw [counts,← Finset.sum_add_distrib]
      have e : ∀ i, (if u i then 1 else 0 : ℕ) + (if u i then 0 else 1 : ℕ) = 1 :=
        fun i => by split <;> simp
      simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    omega
  refine (pow_dvd_pow (m:ℤ) hs).trans ?_
  rw [← Finset.prod_pow_eq_pow_sum, strand]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  cases u i <;> simp [coordinate,hi]

lemma pay [Finite X] (hD : D.Nonempty) (hL : B.supp ⊆ D) (hx : H.val B x ≤ ↑h)
    (hy : H.val B y ≤ ↑(h-g)) (hg : 4*H.toll D + 2 ≤ g) (n : ℕ) :
    H.val (B.pow (2*n)) (late (x-y) y (2*n) (1/2)) ≤ ↑(2*(n:ℝ)*h-2*n) := by
  have ht := H.toll_nn D
  have hz := H.add hD hL hx (z:=-y) (by
    rw [H.neg];exact hy.trans (WithBot.coe_le_coe.mpr (by linarith)))
  rw [← sub_eq_add_neg] at hz
  have hy' : H.val B y ≤ ↑(h + H.toll D - g) :=
    hy.trans (WithBot.coe_le_coe.mpr (by linarith))
  refine (late_bound hD hL (by linarith : 0 ≤ g) hz hy' (2*n) (1/2)).trans
    (WithBot.coe_le_coe.mpr ?_)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

lemma match_power (hi : ∀ z, (m:ℤ) ∣ x z-y z) (n : ℕ) :
    ∃ z, ((m^n:ℕ):ℤ) • z = tpow x (2*n) + -late (x-y) y (2*n) (1/2) := by
  obtain ⟨z,hz⟩ := div_scalar (divisibility hi n)
  have h := cuts (x-y) y (2*n) (1/2)
  rw [sub_add_cancel,hz] at h
  exact ⟨z,by rw [h,add_neg_cancel_right]⟩

end
end Ledger
