import IntegerBook

/- A single denominator is sufficient. Both summands in the condition
are integral, and the common scale is a power of that denominator. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [Finite X]

/-- A nonzero integral tensor cannot be approximated at all orders by
cheaper ones with exponentially small Euclidean error. -/
def Tested (H : Book S) : Prop :=
  ∀ {X : Type} [Finite X] (B : Board S X) {T : X → ℤ}, T ≠ 0 →
  ∀ m : ℕ, 0 < m →
    ¬ ∀ n : ℕ, ∃ E Z : (Fin n → X) → ℤ,
       ((m:ℤ)^n) • tpow T n = E + Z ∧ Arch E (n * (log m - 1)) ∧
       H.val (B.pow n) Z ≤ ↑(n * (H.real B T - 1))

omit [Finite X] in
lemma tpow_scale (f : X → ℤ) (n : ℕ) (m : ℤ) :
    tpow (m • f) n = m^n • tpow f n := by
  funext z
  simp [Finset.prod_mul_distrib]

lemma div_scalar {X : Type} {f : X → ℤ} {m : ℤ} (h : ∀ x, m ∣ f x) : ∃ g : X → ℤ, f = m • g := by
  choose g hg using h
  exact ⟨g,funext hg⟩

lemma common_denom {X : Type} {x y : X → ℤ} {m : ℕ}
    (h : ∀ i, (m:ℤ) ∣ x i-y i) : ∃ z, (m:ℤ) • z = x + -y := by
  obtain ⟨z,hz⟩ := div_scalar (f:=x-y) h
  exact ⟨z,by rw [← hz,sub_eq_add_neg]⟩

namespace Book
variable {H : Book S} {B : Board S X} {x y z : X → ℤ}
    {c u b t : ℝ} {D : Finset S}

lemma stability (hD : D.Nonempty) (hL : B.supp ⊆ D) {m : ℕ}
    (hm : 0 < m) (he : (m:ℤ) • z = x + y) (hp : ↑c ≤ H.val B x)
    (hy : H.val B y ≤ ↑b) (hl : b + H.toll D < c) :
    z ≠ 0 ∧ c ≤ H.real B z + H.toll D := by
  have hn : (m:ℤ) ≠ 0 := by positivity
  have bound (k : ℝ) (hk : H.val B z ≤ ↑k) (hbk : b ≤ k) : c ≤ k + H.toll D := by
    have h := H.add (x:=(m:ℤ) • z) (z:=-y) hD hL
      ((H.scale B z hn).le.trans hk) ((H.neg B y).le.trans
        (hy.trans (WithBot.coe_le_coe.mpr hbk)))
    rw [he,add_neg_cancel_right] at h
    exact WithBot.coe_le_coe.mp (hp.trans h)
  have hz : z ≠ 0 := by
    intro h
    exact hl.not_ge (bound b (by simp [h]) le_rfl)
  refine ⟨hz,?_⟩
  by_cases hlt : H.real B z ≤ b
  · exact (hl.not_ge (bound b ((H.val_le_real ..).trans (WithBot.coe_le_coe.mpr hlt)) le_rfl)).elim
  exact bound _ (H.val_le_real ..) (le_of_not_ge hlt)

end Book

end
end Ledger
