import WordFits

/- Chapter 7. Convert the retained real combination to dyadic coefficients with a linear bit budget and one bit of precision to spare for substitution. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {p c L k : ℕ} {τ ε : ℝ} {f : X → ℤ} {A C : Menu S}

lemma size_bits (k n : ℕ) : box (k*n) ≤ exp (k*n:ℝ) := by
  rw [← expo,Real.exp_le_exp]
  have h := mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) (k*n))
    (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
  simpa only [Nat.cast_mul] using h

lemma terms_bits (h : 8*τ ≤ log 2) (n : ℕ) : exp (8*τ*n) ≤ box n := by
  rw [← expo]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

lemma Fit.round (h : Fit E n P x (w*n) (b*n) (8*τ*n) (-19*w*n))
    (h0 : ∀ j, Close ((p+3)*n) (f j) (x j)) (hn : 0 < n) (hw : p+3 ≤ w)
    (ht : 8*τ ≤ log 2) (hk : exp (b*n) ≤ box (k*n))
    (hu : ∀ y, Outputs E n P y → ∀ j, |(y j:ℝ)| ≤ box (L*n)) :
    Approx E n P f (p*n+1) ((p+L+k+4)*n) (exp (8*τ*n)) := by
  obtain ⟨I,F,u,y,hi,he,hv,ho⟩ := h
  have q : (p+3)*n ≤ w*n := Nat.mul_le_mul_right n hw
  have e : -19*w*(n:ℝ) ≤ -(↑((p+3)*n):ℝ) := by
    have v : (↑((p+3)*n):ℝ) ≤ (w:ℝ)*n := by exact_mod_cast q
    linarith only [v,show 0 ≤ (w:ℝ)*n by positivity]
  have z := Approx.from_real (a:=p*n+1) (f:=f) (u:=u) (v:=y)
    (show (Fintype.card I:ℝ) ≤ exp (8*τ*n) from hi) (terms_bits ht n)
    (fun i => (he i).trans hk) hv (fun i => hu _ (hv i))
    (fun j => merge (by rw [Nat.add_mul];omega) (h0 j) ((ho j).close e q))
  exact z.weaken (Finset.Subset.refl _) le_rfl (by simp only [Nat.add_mul];omega) le_rfl

end Ledger.Lift

end

