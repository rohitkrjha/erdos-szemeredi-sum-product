import BranchPruning

/- Chapter 7. Make the single scalar lift after forming the whole word. The same algebra works at this length. A prescribed multiplier of exponential size is allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1860000
noncomputable section
open Classical
namespace Ledger.Lift
open Real (log exp)

open Dyad Filter
open scoped Pointwise
variable {S X Y I : Type} {P : Board S X} {Q : Board S Y} {H : Graded S}
    {D E : Finset (ℕ × Tile S)} {n a w m d : ℕ} {b r t s g v : ℝ}
    {x y : X → ℝ} [Finite X] [Finite Y]
variable {K B γ τ E₀ δ R : ℝ} {p : ℕ} {F : Fin (d+1) → X → ℝ}
    {u : Row d}

lemma Errors.scalar (h : Errors d n m E₀ δ) (hB : B ≤ E₀) (hd : δ ≤ 1) (v : ℝ) :
    ∃ u ∈ alg d, |u 0-v| ≤ exp (-B*n) ∧ ∀ j : Fin d, |u j.succ| ≤ exp n := by
  obtain ⟨a,q,k⟩ := h.entry v
  refine ⟨evalZ m a, evalZ_mem m a,q.trans (Real.exp_le_exp.mpr ?_),
    fun j => (k j).trans (Real.exp_le_exp.mpr ?_)⟩
  · exact mul_le_mul_of_nonneg_right (neg_le_neg hB) (Nat.cast_nonneg _)
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) hd

lemma Model.fit {U : Pack S}
    (h : Model H d w γ K B n (Tile.make U) (b*n) (2*τ*n) n)
    (pay : Pays H D) (hg : 0 ≤ γ) (k : Adequate K B (R+K) w)
    (hw : 0 < w) (hn : 0 < n) (ht : τ ≤ 1)
    (hm : (Nat.card U.X:ℝ) ≤ exp (w*n:ℝ)) (hd : Terms (Fin d) (τ*n))
    (q : Errors d n m E₀ δ) (hB : B ≤ E₀) (hδ : δ ≤ 1)
    (hv : |v| ≤ exp (R*n)) :
    Fit D n U.B (fun y => v*(U.x y:ℝ)) (w*n) ((1+b)*n) (7*τ*n) (-20*w*n) := by
  obtain ⟨V,e,c,hc,J,F,p,f,i,a,o⟩ := h
  obtain ⟨u,hu,l,s⟩ := q.scalar hB hδ (v*c)
  obtain ⟨z,hz,g⟩ := Tile.make_eq.mp e.symm
  have md : (Nat.card V.X:ℝ) ≤ exp (w*n:ℝ) := by rwa [← Nat.card_congr z]
  have bound : |v*c| ≤ exp ((R+K)*n) := by rw [add_mul];exact abs_times hv hc
  have y := Fit.sum i (fun j => (a j).fit pay hg k hw hn ht md hd hu l s bound)
  refine (y.enlarge le_rfl (le_of_eq (by ring : 2*τ*n+5*τ*n = 7*τ*n))
    (show 2*τ*n + -22*w*n ≤ -20*w*n from ?_)).back (e:=z) hz ?_
  · have h1 : τ ≤ w := ht.trans (by exact_mod_cast hw)
    linarith only [mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α:=ℝ) n)]
  intro j
  simp only [g,o,← Finset.mul_sum,mul_assoc]

end Ledger.Lift

end

