import RealFits

/- Chapter 7. Flatten a finite family of approximations. Both the term budget and the absolute error grow by a factor bounded by the number of summands. -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]

lemma Terms.sigma [Fintype I] {J : I → Type} [∀ i, Fintype (J i)] (hi : Terms I s)
    (hj : ∀ i, Terms (J i) r) : Terms (Σ i, J i) (s+r) := by
  rw [Terms,Fintype.card_sigma,Nat.cast_sum,Real.exp_add]
  refine (Finset.sum_le_sum (g:=fun _ => exp r) (fun i _ => hj i)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hi (Real.exp_pos _).le

lemma Fit.sum [Fintype I] {f : I → X → ℝ} (hi : Terms I s)
    (h : ∀ i, Fit D n P (f i) a b r t) :
    Fit D n P (fun y => ∑ i, f i y) a b (s+r) (s+t) := by
  unfold Fit at h
  choose J G c u z k p e using h
  let _ : ∀ i, Fintype (J i) := G
  refine ⟨Σ i, J i,inferInstance,fun q => c q.1 q.2,fun q => u q.1 q.2,hi.sigma z,
    fun q => k _ _,fun q => p _ _,fun y => ?_⟩
  rw [Fintype.sum_sigma]
  exact Near.sum hi (fun i => e i y)

def Pays (H : Graded S) (D : Finset (ℕ × Tile S)) :=
  ∀ {n j x}, GWord H n j x → 0 ≤ j → Word D n x

lemma Span.paid {j : ℤ} (h : Span H n j P x b r) (p : Pays H D) (e : 0 ≤ j)
    {u : ℝ} (q : |u| ≤ exp g) : Fit D n P (fun y => u*x y) a (g+b) r t := by
  obtain ⟨I,F,c,f,hi,hc,hf,k⟩ := h
  refine ⟨I,F,fun i => u*c i,f,hi,fun i => abs_times q (hc i),fun i l => p (hf i l) e,
    fun y => ⟨0,?_⟩⟩
  simp only [k,Finset.mul_sum,mul_assoc,sub_self,Int.cast_zero,mul_zero,abs_zero]
  exact (Real.exp_pos _).le

end Ledger.Lift

end

