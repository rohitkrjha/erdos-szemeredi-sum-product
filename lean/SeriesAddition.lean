import WordGrouping
import SeriesRules

/- At the level of powers every fixed overhead disappears, and the
n + 1 possible counts contribute only a subexponential factor. -/
set_option autoImplicit false
set_option maxHeartbeats 810000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter
lemma many_counts {δ : ℝ} (he : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1) ≤ exp (n*δ) := by
  filter_upwards [big (show 0 < (δ/2)^2 by positivity) 1] with n hn
  have hg := mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hs := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ((n:ℝ)*(δ/2))) 2
  rw [sq (exp _),← Real.exp_add,show (n:ℝ)*(δ/2)+n*(δ/2) = n*δ by ring] at hs
  linarith only [hg,hs,mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) he.le]

variable {S X : Type} [Finite X] {H : Book S} {B : Board S X} {D : Finset S}
    {x y : X → ℤ} {p : ℕ} {a ρ : ℝ}


lemma Plain.add (hx : Plain H p ρ B x a) (hy : Plain H p ρ B y a)
    (hD : D.Nonempty) (hs : B.supp ⊆ D) :
    Plain H p ρ B (x+y) (a+H.toll D) := by
  intro ε hε
  obtain ⟨c,_,hc⟩ := hx.all (half_pos hε)
  obtain ⟨d,_,hd⟩ := hy.all (half_pos hε)
  filter_upwards [many_counts (half_pos hε),big (half_pos hε) (c+d)] with n hn hcd
  rw [strand_sum,← Fintype.sum_fiberwise indexOfWord]
  have hk (j : Fin (n+1)) :
      Budget H p ρ (B.pow n) (∑ w : wordsOf j, strand x y w.val)
        (n*(a+H.toll D+ε)) (n*(ε/2)) := by
    have hh := Budget.by_count hD hs j (hc _) (hd _)
    have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    rw [Nat.cast_sub hj] at hh
    exact hh.mono (by linarith only [hcd]) (by exact le_of_eq (by ring))
  refine (Budget.merge hk (v:=n*(ε/2)) ?_).mono le_rfl (by exact le_of_eq (by ring))
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hn


end
end Ledger
