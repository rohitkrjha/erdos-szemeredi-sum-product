import DifferenceMass

/- At a dyadic step g one translate makes both error terms small
relative to the second difference at the half step. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {f : ℤ → ℝ} {u : ℝ}

lemma dyadic (h : Summable (gap f 1)) (j : ℕ) :
    Summable (gap f (2^j)) ∧
      (∑' i, gap f (2^j) i) = ((2:ℝ)^j)^2 * (∑' i, gap f 1 i) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [pow_succ',pow_succ']
    obtain ⟨a,b⟩ := twice_sum ih.1
    rw [b,ih.2]
    exact ⟨a,by ring⟩

lemma suitable (hl : ∀ k, |slope f k| ≤ u) (hc : ∀ i j, 0 ≤ gap f i j)
    (hx : ∃ n : ℕ, 0 < gap f (2^n) 0) (j : ℕ) :
    ∃ k, gap f (2*2^j) k + (2*(2:ℝ)^j)^2 * gap f 1 k < 10 * gap f (2^j) k := by
  have h := finite_total hl (hc 1)
  obtain ⟨n,hn⟩ := hx
  have hp := (dyadic h n).1.tsum_pos (hc _) 0 hn
  rw [(dyadic h n).2] at hp
  have hq := pos_of_mul_pos_right hp (sq_nonneg _)
  obtain ⟨a,b⟩ := dyadic h j
  obtain ⟨c,d⟩ := twice_sum a
  by_contra! he
  have hi := (a.mul_left 10).tsum_le_tsum he (c.add (h.mul_left ((2*2^j)^2)))
  rw [Summable.tsum_add c (h.mul_left _),tsum_mul_left,tsum_mul_left,d,b] at hi
  linarith only [hi,show 0 < ((2:ℝ)^j)^2 * (∑' i, gap f 1 i) by positivity]

end
end Ledger.Bend
