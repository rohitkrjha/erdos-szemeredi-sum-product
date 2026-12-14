import ImproveMotion

/- Simultaneous midpoint interpolation follows by iterating the
uniform improvement. None of the off-diagonal entries must be optimal. -/
set_option autoImplicit false
set_option maxHeartbeats 895000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {H : Book S} {p n : ℕ} {ρ : ℝ} {D : Finset S} {a b : S}

lemma Midway.next_leg (old : Midway H p ρ D n) (hg : Geometric H)
    (ha : a ∈ D) (hb : b ∈ D) (hz : center a b ∈ D)
    {Z I : Type} [Finite Z] [Finite I] {L R M : Board S Z} (w : Walk D n L R M)
    {x : I × Z → ℤ} {h m : ℝ}
    (u : Tight H p ρ (withinSet D) (atSite a I L) x h)
    (r : Tight H p ρ (withinSet D) (atSite b I R) x m) :
    Tight H p ρ (withinSet D) (atSite (center a b) I M) x ((h+m)/2) := by
  by_cases hab : a = b
  · subst b
    rw [center_same]
    exact old.along w ha u r
  have steps (j : ℕ) : FourBound H p ρ D n a b ((1/4)/(2^j)) := by
    induction j with
    | zero =>
      rw [pow_zero,div_one]
      exact old.start hg ha hb hz
    | succ j ih =>
      rw [pow_succ,← div_div]
      exact ih.improve hg hab ha hb hz
  let k := H.real (atSite b I L) x
  let l := H.real (atSite a I R) x
  have v : Tight H p ρ (withinSet D) (atSite b I L) x k :=
    Tight.initial (H.val_le_real ..)
  have q : Tight H p ρ (withinSet D) (atSite a I R) x l :=
    Tight.initial (H.val_le_real ..)
  apply Tight.tight
  intro ε he
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (((1/4)*((l-m)-(h-k)))/ε)
    (show (1:ℝ) < 2 by norm_num)
  apply (steps j w u v q r).mono
  unfold mix
  apply add_le_add_right
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < 2^j)]
  linarith only [(div_lt_iff₀ he).mp hj]

theorem Geometric.midway (hg : Geometric H) (p : ℕ) (ρ : ℝ) (D : Finset S) (n : ℕ) :
    Midway H p ρ D n := by
  induction n with
  | zero =>
    intro Z _ L R M w x h m u r
    cases w with
    | fixed _ => exact (u.min r).mono (by linarith only [min_le_left h m,min_le_right h m])
  | succ n ih =>
    intro Z _ L R M w x h m u r
    cases w with
    | next q ha hb hz e e₁ e₂ e₃ =>
      exact e₃.bwd (ih.next_leg hg ha hb hz q (e₁.fwd u) (e₂.fwd r))


end
end Ledger
