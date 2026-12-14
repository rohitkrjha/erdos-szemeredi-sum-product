import PseudometricImprovement

/- Joint midpoint convexity of the auxiliary comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} 
    {τ : Tariff S} {p n : ℕ} {ρ : ℝ} {D : Finset S} {a b z : S}

lemma Halfway.next_leg (old : Halfway τ p ρ D n) (way : StepAlong τ a b z)
    (ha : a ∈ D) (hb : b ∈ D) (hz : z ∈ D)
    {Z I : Type} [Finite Z] [Finite I] {L R M : Board S Z} (w : Travel τ D n L R M)
    {x : I × Z → ℤ} {h m : ℝ}
    (u : Tight τ.book p ρ (withinSet D) (atSite a I L) x h)
    (r : Tight τ.book p ρ (withinSet D) (atSite b I R) x m) :
    Tight τ.book p ρ (withinSet D) (atSite z I M) x ((h+m)/2) := by
  rcases way with ⟨rfl,rfl⟩|⟨hg,hab⟩
  · exact old.along w ha u r
  have steps (j : ℕ) : FourMetric τ p ρ D n a b z ((1/4)/(2^j)) := by
    induction j with
    | zero =>
      rw [pow_zero,div_one]
      exact old.start hg hab ha hb hz
    | succ j ih =>
      rw [pow_succ,← div_div]
      exact ih.improve hab ha hb hz
  let k := τ.book.real (atSite b I L) x
  let l := τ.book.real (atSite a I R) x
  have v : Tight τ.book p ρ (withinSet D) (atSite b I L) x k :=
    Tight.initial (τ.book.val_le_real ..)
  have q : Tight τ.book p ρ (withinSet D) (atSite a I R) x l :=
    Tight.initial (τ.book.val_le_real ..)
  apply Tight.tight
  intro ε he
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (((1/4)*((l-m)-(h-k)))/ε)
    (show (1:ℝ) < 2 by norm_num)
  apply (steps j w u v q r).mono
  unfold mix
  apply add_le_add_right
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < 2^j)]
  linarith only [(div_lt_iff₀ he).mp hj]

theorem Tariff.midway (τ : Tariff S) (p : ℕ) (ρ : ℝ) (D : Finset S) (n : ℕ) :
    Halfway τ p ρ D n := by
  induction n with
  | zero =>
    intro Z _ L R M w x h m u r
    cases w with
    | fixed _ => exact (u.min r).mono (by linarith only [min_le_left h m,min_le_right h m])
  | succ n ih =>
    intro Z _ L R M w x h m u r
    cases w with
    | next q way ha hb hz e e₁ e₂ e₃ =>
      exact e₃.bwd (ih.next_leg way ha hb hz q (e₁.fwd u) (e₂.fwd r))


end
end Ledger
