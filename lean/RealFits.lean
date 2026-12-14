import RealRemainder

/- Chapter 7. Finite linear combinations with real coefficients and a fixed dyadic modulus. Small inputs may be dropped without paying for a term. -/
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

def Fit (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) (x : X → ℝ)
    (a : ℕ) (b r t : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (c : I → ℝ) (f : I → X → ℤ),
    Terms I r ∧ (∀ i, |c i| ≤ exp b) ∧ (∀ i, Outputs D n P (f i)) ∧
    ∀ y, Near a t (x y) (∑ i, c i * (f i y:ℝ))

lemma Fit.small (h : ∀ y, |x y| ≤ exp t) : Fit D n P x a b r t := by
  refine ⟨Empty,inferInstance,0,0,?_,fun i => i.elim,fun i => i.elim,fun y => ⟨0,?_⟩⟩
  · simpa [Terms] using (Real.exp_pos r).le
  simpa using h y

lemma Fit.enlarge (h : Fit D n P x a b r t) (hb : b ≤ g) (hr : r ≤ s) (ht : t ≤ v) :
    Fit D n P x a g s v := by
  obtain ⟨I,F,c,f,u,w,p,o⟩ := h
  exact ⟨I,F,c,f,u.mono hr,fun i => (w i).trans (Real.exp_le_exp.mpr hb),p,
    fun y => (o y).weaken ht⟩

lemma Fit.adjust (h : Fit D n P y a b r t) (e : ∀ j, Near a t (x j) (y j))
    (k : t+1 ≤ v) : Fit D n P x a b r v := by
  obtain ⟨I,F,c,f,u,w,p,o⟩ := h
  exact ⟨I,F,c,f,u,w,p,fun j => (o j).adjust (e j) k⟩

lemma Fit.back {y : Y → ℝ} (h : Fit D n Q y a b r t) {e : X ≃ Y}
    (he : ∀ s i j, P.rel s i j ↔ Q.rel s (e i) (e j)) (hx : ∀ i, x i = y (e i)) :
    Fit D n P x a b r t := by
  obtain ⟨I,F,c,f,u,w,p,o⟩ := h
  exact ⟨I,F,c,fun i => f i ∘ e,u,w,fun i => (p i).back (e:=e) he (fun _ => rfl),
    fun j => by rw [hx];exact o (e j)⟩

end Ledger.Lift

end

