import WordParts

/- An integral comparison at the real place. The denominator can be
arbitrarily large, provided the small summand saves enough of its size. -/
set_option autoImplicit false
set_option maxHeartbeats 730000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [Finite X] {H : Book S} {B : Board S X} {D : Finset S}
  {m : ℕ} {x y : X → ℤ} {u d b g θ : ℝ}

lemma Tested.small (ht : Tested H) (hD : D.Nonempty) (hL : B.supp ⊆ D)
    (hm : 0 < m) (hi : ∃ z, (m:ℤ) • z = x + y)
    (hx : Arch x u) (hy : Arch y (u+d)) (hd : 0 ≤ d)
    (hsep : u+θ*d+log 2 ≤ log m - 1)
    (hg : H.toll D ≤ g) (hθ : 2*H.toll D + 1 ≤ θ*g)
    (hp : H.val B y ≤ ↑b) : H.val B x ≤ ↑(b+g) := by
  by_contra! hh
  have hn : x ≠ 0 := by intro e; simp [e] at hh
  rw [H.val_eq_real B hn,WithBot.coe_lt_coe] at hh
  obtain ⟨z,hz⟩ := hi
  obtain ⟨hnz,hcost⟩ := Book.stability hD hL hm hz (H.val_eq_real B hn).ge hp
    (by linarith)
  apply ht B hnz m hm
  intro n
  refine ⟨early x y n θ,late x y n θ,?_,?_,?_⟩
  · rw [← tpow_scale,hz,cuts _ _ _ θ]
  · exact (early_bound hx hy hd n θ).mono (mul_le_mul_of_nonneg_left hsep (Nat.cast_nonneg _))
  have hx' := (H.val_eq_real B hn).le.trans (WithBot.coe_le_coe.mpr hcost)
  have hy' : H.val B y ≤ ↑(H.real B z + H.toll D - g) :=
    hp.trans (WithBot.coe_le_coe.mpr (by linarith))
  exact (late_bound hD hL ((H.toll_nn _).trans hg) hx' hy' n θ).trans
    (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)))

end
end Ledger
