import MapAction
import RationalValues

/- Chapter 7. Factor a rational local map at a fixed pivot. Clear each site separately and retain just one scalar, so the factors themselves are integer valued. -/
set_option autoImplicit false
set_option maxHeartbeats 1780000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}

lemma integer_factors [Finite X] {f : X → ℚ} (h : P.Pure f) (D : Finset R)
    (p : Covers P D) :
    ∃ c : ℚ, ∃ v : R → X → ℤ, (∀ s, P.At s (v s)) ∧
      ∀ x, f x = c * (intMap v D x:ℚ) := by
  by_cases e : f = 0
  · exact ⟨0,fun _ _ => 1,fun _ _ _ _ => rfl,by simp [e]⟩
  obtain ⟨z,hz⟩ := Function.ne_iff.mp e
  have t : f z ≠ 0 := hz
  let v (s : R) (x : X) := f (P.replace s z x) / f z
  choose m u hu using fun s => clearable (v s)
  let M := ∏ s ∈ D, (m s:ℚ)
  have hm : 0 < M := Finset.prod_pos fun s _ => Nat.cast_pos.mpr (hu s).1
  refine ⟨f z/M,u,fun s x y q => ?_,fun x => ?_⟩
  · apply Int.cast_injective (α:=ℚ)
    rw [(hu s).2,(hu s).2]
    dsimp only [v]
    rw [show P.replace s z x = P.replace s z y from P.get_eq s z _ _ q]
  have a : (intMap u D x:ℚ) = M * ∏ s ∈ D, v s x := by
    rw [intMap,Int.cast_prod]
    simp only [M,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun s _ => (hu s).2 x)
  rw [a,← mul_assoc,div_mul_cancel₀ _ hm.ne']
  exact h.pieces t D x fun s hs => p s hs _ _

end Ledger.Lift

end

