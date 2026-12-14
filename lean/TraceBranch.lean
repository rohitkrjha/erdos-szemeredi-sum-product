import SliceError
import IntegralMaps

/- Chapter 7. Record the competing bounds on the same term at all real coordinates. A correction of length p gains Bp in the principal exponent at a secondary cost of Kp. -/
set_option autoImplicit false
set_option maxHeartbeats 1680000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

variable {S X Y : Type} {P : Board S X} {Q : Board S Y} {H H' : Graded S}
    {d w n m p q : ℕ} {γ K B b r t b' r' t' : ℝ}
    {F : Fin (d+1) → X → ℝ} {G : Fin (d+1) → Y → ℝ}
    {x y : Tile S} [Finite X] [Finite Y]

def Branch (H : Graded S) (w : ℕ) (γ K B : ℝ) (n : ℕ) (P : Board S X) (p : ℕ)
    (F : Fin (d+1) → X → ℝ) (b r t : ℝ) :=
  (∀ y, Multiple (w*n) (fun i => F i y)) ∧
  (∀ y, |F 0 y| ≤ exp (K*n - B*p)) ∧
  ∀ i : Fin d, Spectrum H n P (F i.succ) γ b r (saving w n + K*p+t)

lemma Branch.enlarge (h : Branch H w γ K B n P p F b r t) (u : H ⊆ H')
    (hb : b ≤ b') (hr : r ≤ r') (ht : t ≤ t') :
    Branch H' w γ K B n P p F b' r' t' :=
  ⟨h.1,h.2.1,fun i => (h.2.2 i).enlarge u hb hr (add_le_add le_rfl ht)⟩

lemma Branch.join (h : Branch H w γ K B n P p F b r t)
    (k : Branch H w γ K B m Q q G b' r' t') :
    Branch H w γ K B (n+m) (P.prod Q) (p+q) (fun i => tmul (F i) (G i))
      (b+b') (r+r') (t+t') := by
  refine ⟨fun y => ?_,fun y => ?_,fun i => ?_⟩
  · rw [Nat.mul_add]
    exact (h.1 y.1).mul (k.1 y.2)
  · refine (abs_times (h.2.1 y.1) (k.2.1 y.2)).trans (Real.exp_le_exp.mpr ?_)
    push_cast
    exact le_of_eq (by ring)
  refine ((h.2.2 i).join (k.2.2 i)).enlarge (Finset.Subset.refl _) le_rfl le_rfl ?_
  rw [saving_add,Nat.cast_add]
  exact le_of_eq (by ring)

lemma Branch.idle (H : Graded S) (w d : ℕ) (γ K B : ℝ) :
    Branch H w γ K B 0 (Pack.idle S).B 0 (fun _ : Fin (d+1) => 1) 0 0 0 := by
  refine ⟨fun y => ?_,fun y => by simp,fun i => ?_⟩
  · rw [Nat.mul_zero]
    exact Multiple.bare (alg d).one_mem
  simpa [saving] using Spectrum.one H γ

end Ledger.Lift

end

