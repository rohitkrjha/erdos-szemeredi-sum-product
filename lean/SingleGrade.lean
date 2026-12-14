import WeightedOutput

/- Chapter 7. An exact real linear combination of a controlled number of integer outputs of the same grade. -/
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

def Span (H : Graded S) (n : ℕ) (z : ℤ) (P : Board S X) (x : X → ℝ) (b r : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (f : I → X → ℤ),
    Terms I r ∧ (∀ i, |c i| ≤ exp b) ∧ (∀ i, Eligible H n z P (f i)) ∧
    ∀ y, x y = ∑ i, c i * (f i y:ℝ)

lemma Span.enlarge (h : Span H n i P x b r) (hk : H ⊆ K) (hb : b ≤ c) (hr : r ≤ s) :
    Span K n i P x c s := by
  obtain ⟨I,F,u,f,t,e,g,w⟩ := h
  exact ⟨I,F,u,f,t.mono hr,fun i => (e i).trans (Real.exp_le_exp.mpr hb),
    fun i => (g i).mono hk,w⟩

lemma Span.join (h : Span H n i P x b r) (k : Span H m j Q y c s) :
    Span H (n+m) (i+j) (P.prod Q) (tmul x y) (b+c) (r+s) := by
  obtain ⟨I,F,u,f,t,e,g,w⟩ := h
  obtain ⟨J,G,v,l,hj,p,q,o⟩ := k
  refine ⟨I × J,inferInstance,fun a => u a.1 * v a.2,fun a => tmul (f a.1) (l a.2),
    t.join hj,fun a => abs_times (e _) (p _),fun a => (g _).join (q _),fun a => ?_⟩
  rw [tmul_apply,w,o,Finset.sum_mul_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [tmul_apply,Int.cast_mul]
  ring

lemma Span.one (H : Graded S) : Span H 0 0 (Pack.idle S).B 1 0 0 := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => (Pack.idle S).x,
    Terms.unit le_rfl,fun _ => by simp,fun _ _ => GWord.nil,fun j => ?_⟩
  simp [Pack.idle]
  exact Int.cast_one.symm

end Ledger.Lift

end

