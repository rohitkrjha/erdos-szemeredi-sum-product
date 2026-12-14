import SingleGrade

/- Chapter 7. Keep the analytic bound on each whole grade separate from the number and size of the coefficients in its expansion. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
variable {S X Y I J : Type} {P : Board S X} {Q : Board S Y} {H K : Graded S}
    {n m d w : ℕ} {i j : ℤ} {a b c r s t γ : ℝ}
    {x : X → ℝ} {y : Y → ℝ}
variable [Finite X] [Finite Y]

def Spectrum (H : Graded S) (n : ℕ) (P : Board S X) (x : X → ℝ) (γ b r a : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (z : I → ℤ) (f : I → X → ℝ),
    Terms I r ∧ (∀ i, Span H n (z i) P (f i) b r) ∧
    (∀ i y, |f i y| ≤ (Nat.card X:ℝ) * exp (a+γ*z i)) ∧
    ∀ y, x y = ∑ i, f i y

lemma Spectrum.enlarge {e : ℝ} (h : Spectrum H n P x γ b r a)
    (hk : H ⊆ K) (hb : b ≤ c) (hr : r ≤ s) (ha : a ≤ e) :
    Spectrum K n P x γ c s e := by
  obtain ⟨I,F,z,f,t,g,u,w⟩ := h
  refine ⟨I,F,z,f,t.mono hr,fun i => (g i).enlarge hk hb hr,fun i y => (u i y).trans ?_,w⟩
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add ha le_rfl)) (Nat.cast_nonneg _)

lemma Spectrum.join (h : Spectrum H n P x γ b r a) (k : Spectrum H m Q y γ c s t) :
    Spectrum H (n+m) (P.prod Q) (tmul x y) γ (b+c) (r+s) (a+t) := by
  obtain ⟨I,F,z,f,hi,e,g,w⟩ := h
  obtain ⟨J,G,v,l,hj,p,q,o⟩ := k
  refine ⟨I × J,inferInstance,fun u => z u.1 + v u.2,fun u => tmul (f u.1) (l u.2),
    hi.join hj,fun u => (e _).join (p _),fun u y => ?_,fun y => ?_⟩
  · simp only [tmul_apply,abs_mul]
    refine (mul_le_mul (g u.1 y.1) (q u.2 y.2) (abs_nonneg _) (by positivity)).trans ?_
    rw [Nat.card_prod,Nat.cast_mul,mul_mul_mul_comm,← Real.exp_add,Int.cast_add]
    exact le_of_eq (by ring_nf)
  rw [tmul_apply,w,o,Finset.sum_mul_sum,Fintype.sum_prod_type]
  rfl

lemma Spectrum.one (H : Graded S) (γ : ℝ) : Spectrum H 0 (Pack.idle S).B 1 γ 0 0 0 := by
  refine ⟨Unit,inferInstance,fun _ => 0,fun _ => 1,Terms.unit le_rfl,fun _ => Span.one H,
    fun i y => ?_,fun y => by simp⟩
  simp [Pack.idle]

end Ledger.Lift

end

