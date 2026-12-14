import TraceBlock

/- Chapter 7. Estimate the lifted branch and the difference on the actual input. The precision requested in the real algebra is allowed to exceed the desired precision of this particular letter. -/
set_option autoImplicit false
set_option maxHeartbeats 1930000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] {f : X → ℤ} {V : Pack S} {K B δ : ℝ} {m : ℕ}

lemma Block.primary (M : Block g C w n l K P f V) {a : R → X × V.X → Coef d}
    {E : ℝ} (h : ∀ s z, Good m l E δ (M.v s z) (a s z)) (he : 0 ≤ E)
    (hl : B*n ≤ E*l) :
    (∀ y, |act f (realMap a m M.D 0) y| ≤ exp (K*n - B*(0:ℕ))) ∧
    ∀ y, |act f (M.raw - realMap a m M.D 0) y| ≤ exp (K*n - B*n) := by
  have t := map_close h M.kernel M.nn he M.pos
  constructor
  · intro y
    rw [Nat.cast_zero,mul_zero,sub_zero]
    exact (act_bound M.norm M.dim (fun z => (t z).2) y).trans (Real.exp_le_exp.mpr M.loss)
  intro y
  rw [act_sub]
  refine (act_signed M.norm M.dim (fun z => (t z).1) y).trans (Real.exp_le_exp.mpr ?_)
  linarith only [hl,M.loss]

lemma Block.rounded (M : Block g C w n l K P f V) [Fintype V.X] {E : ℝ}
    (h : Errors d l m E δ) (hw : 0 < w) (hs : δ*M.D.card ≤ 1)
    (hj : (d:ℝ)*Fintype.card M.L.J ≤ exp l) :
    ∃ a : R → X × V.X → Coef d, (∀ s, (P.prod (V.B.map i)).At s (a s)) ∧
      (∀ s z, Good m l E δ (M.v s z) (a s z)) ∧
      ∀ j : Fin d, M.L.Est (realMap a m M.D j.succ) (saving w n) := by
  obtain ⟨y,hy⟩ := Function.ne_iff.mp V.live
  have hx : f ≠ 0 := by
    intro e
    subst f
    apply hy
    rw [Pi.zero_apply,← Int.cast_inj (α:=ℝ),M.eq]
    simp [act]
  obtain ⟨x,_⟩ := Function.ne_iff.mp hx
  exact M.L.round h hw M.len hs hj M.cover (x,y) M.loc

end Ledger.Lift

end

