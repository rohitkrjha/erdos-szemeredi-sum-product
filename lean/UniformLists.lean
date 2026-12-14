import UniformLetters

/- Chapter 7. One repetition count and a common alphabet suffice for all the given letters. The short letters can have a different exponent for their number of terms. -/
set_option autoImplicit false
set_option maxHeartbeats 1770000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable {e : ℕ × Tile S} {D : Finset (ℕ × Tile S)} {H G : Graded S}
  {A B K E δ γ ε t τ : ℝ} {s m : ℕ}

def ListModel (D : Finset (ℕ × Tile S)) (l : ℕ) (H : Graded S)
    (d w : ℕ) (γ K B b r t : ℝ) :=
  ∀ e ∈ D, Model H d w γ K B (l*e.1) (e.2^l) (b*↑(l*e.1)) (r*↑(l*e.1)) (t*↑(l*e.1))

lemma Uniform.short (h : Uniform D g C w K B E δ) (hw : 0 < w) (d : ℕ) :
    ∃ H, Rated H C (tax g) ∧ ∃ b, ListModel D 1 H d w g.γ K B b b K := by
  let U (e : ↥D) (H : Graded S) (b : ℝ) := Model H d w g.γ K B e.val.1 e.val.2
    (b*e.val.1) (b*e.val.1) (K*e.val.1)
  have z (e : ↥D) : ∃ H, Rated H C (tax g) ∧ ∃ b, U e H b := by
    obtain ⟨A,s,k,p,a,_⟩ := h.2.2.2.2.2 e e.property
    exact p.leftover hw a d B
  obtain ⟨H,p,b,q⟩ := gather U z (by
    intro e H b H' b' hv i k
    have a := mul_le_mul_of_nonneg_right k (Nat.cast_nonneg (α:=ℝ) e.val.1)
    exact Model.enlarge hv i a a le_rfl)
  refine ⟨H,p,b,fun e he => ?_⟩
  rw [one_mul,pow_one]
  exact q ⟨e,he⟩

lemma Uniform.long (h : Uniform D g C w K B E δ) (hw : 0 < w) (ht : 0 < τ)
    (q : ∀ᶠ l : ℕ in atTop, ∃ m, Errors d l m E δ) :
    ∀ᶠ l : ℕ in atTop, ∃ H, Rated H C (tax g) ∧ ∃ b, ListModel D l H d w g.γ K B b τ 0 := by
  let U (e : ↥D) (l : ℕ) (H : Graded S) (b : ℝ) :=
    Model H d w g.γ K B (l*e.val.1) (e.val.2^l) (b*↑(l*e.val.1)) (τ*↑(l*e.val.1)) 0
  have z (e : ↥D) : ∀ᶠ l : ℕ in atTop, ∃ H, Rated H C (tax g) ∧ ∃ b, U e l H b := by
    obtain ⟨A,s,k,p,a,e,v⟩ := h.2.2.2.2.2 e e.property
    exact p.repeated hw a h.1 h.2.2.1 e v ht q
  filter_upwards [eventually_all.mpr z] with l hl
  obtain ⟨H,p,b,y⟩ := gather (fun e => U e l) hl (by
    intro e H b H' b' u i k
    exact Model.enlarge u i (mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _)) le_rfl le_rfl)
  refine ⟨H,p,b,fun e he => ?_⟩
  rw [zero_mul]
  exact y ⟨e,he⟩

end Ledger.Lift

end

