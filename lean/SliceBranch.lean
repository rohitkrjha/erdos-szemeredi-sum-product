import SliceRounding
import TraceBranch
import KernelCounting

/- Chapter 7. A single map gives a branch if all secondary kernels meet the cost and size bounds. A finite union makes the output dictionary common to all coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Filter
open scoped Pointwise
variable {S R X Y : Type} {i : S → R} {g : Stretch i} {C : Menu S}
    {P : Board R X} {Q : Board S Y} {n l w d k : ℕ} {z : ℤ} {b r a : ℝ}
variable [Fintype X] [Fintype Y] {f : X → ℤ} {K B δ t : ℝ} {p m : ℕ} {D : Finset R}
    {v : R → X × Y → ℤ} {V : Pack S}

lemma Slice.branch (L : Slice g C w n P f) (hn : 0 < n)
    (he : ∀ x, (2:ℤ)^(w*n) ∣ f x) (hj : Terms L.J r)
    {u : Fin (d+1) → X × Y → ℝ} (h : RingMap u)
    (h0 : ∀ y, |act f (u 0) y| ≤ exp (K*n - B*p))
    (hs : ∀ j : Fin d, L.Est (u j.succ) (saving w n + K*p+t))
    (hk : ∀ j : Fin d, ∃ k : ℕ, (k:ℝ) ≤ exp r ∧ Kernels (P.prod (Q.map i)) (u j.succ) k) :
    ∃ H, Rated H C (tax g) ∧ ∃ b,
      Branch H w g.γ K B n Q p (fun i => act f (u i)) b r t := by
  let A := saving w n + K*p+t
  have e (j : Fin d) : ∃ H, Rated H C (tax g) ∧ ∃ b,
      Spectrum H n Q (act f (u j.succ)) g.γ b r A := by
    obtain ⟨k,hk,t⟩ := hk j
    exact L.expand hn t hk hj (hs j)
  obtain ⟨H,hH,b,y⟩ := gather
    (fun (j : Fin d) H b => Spectrum H n Q (act f (u j.succ)) g.γ b r A) e
    (fun _ _ _ _ _ q l k => q.enlarge l k le_rfl le_rfl)
  exact ⟨H,hH,b,h.action he,h0,y⟩

end Ledger.Lift

end

