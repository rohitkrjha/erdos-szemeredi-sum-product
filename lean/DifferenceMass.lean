import Mathlib

/- A discrete averaging argument for the choice of axis. The mass
of the second differences quadruples each time the step is doubled. -/
set_option autoImplicit false
set_option maxHeartbeats 785000
namespace Ledger.Bend
noncomputable section
open Classical
open Real (log exp)

variable {f : ℤ → ℝ} {u : ℝ}

def gap (f : ℤ → ℝ) (n k : ℤ) := f (k+n) + f (k-n) - 2*f k
def slope (f : ℤ → ℝ) (k : ℤ) := f k - f (k-1)

lemma gap_one (f : ℤ → ℝ) (k : ℤ) : gap f 1 k = slope f (k+1)-slope f k := by
  unfold gap slope
  rw [add_sub_cancel_right]
  ring

lemma double (f : ℤ → ℝ) (n k : ℤ) :
    gap f (2*n) k = gap f n (k+n) + 2*gap f n k + gap f n (k+(-n)) := by
  unfold gap
  rw [show k+n+n = k+2*n by ring, show k + -n - n = k-2*n by ring,
    add_sub_cancel_right, show k + -n + n = k by ring,← sub_eq_add_neg]
  ring

lemma finite_total (hl : ∀ k, |slope f k| ≤ u) (hc : ∀ k, 0 ≤ gap f 1 k) :
    Summable (gap f 1) := by
  have hm : Monotone (slope f) := monotone_int_of_le_succ fun j =>
    sub_nonneg.mp ((gap_one f j) ▸ hc j)
  have aux (s : Finset ℤ) (z : ℤ) (h : ∀ j ∈ s, j < z) :
      ∑ j ∈ s, gap f 1 j ≤ slope f z + u := by
    induction s using Finset.induction_on_max generalizing z with
    | empty =>
      rw [Finset.sum_empty]
      linarith only [(abs_le.mp (hl z)).1]
    | insert j s he ih =>
      rw [Finset.sum_insert (show j ∉ s from fun e => (lt_irrefl j) (he j e)),gap_one]
      have hj := h j (Finset.mem_insert_self ..)
      linarith only [ih j he,hm (show j+1 ≤ z by omega)]
  refine summable_of_sum_le (c:=2*u) hc fun s => ?_
  obtain ⟨z,hz⟩ := s.finite_toSet.bddAbove
  have hs (j) (hj : j ∈ s) : j < z+1 := by have := hz hj; omega
  linarith only [aux s (z+1) hs,(abs_le.mp (hl (z+1))).2]

lemma twice_sum {n : ℤ} (h : Summable (gap f n)) :
    Summable (gap f (2*n)) ∧
      (∑' i, gap f (2*n) i) = 4*(∑' i, gap f n i) := by
  have hp : Summable (fun i => gap f n (i+n)) := (Equiv.addRight n).summable_iff.mpr h
  have hm : Summable (fun i => gap f n (i+(-n))) := (Equiv.addRight (-n)).summable_iff.mpr h
  have e : gap f (2*n) = fun i => gap f n (i+n)+2*gap f n i+gap f n (i+(-n)) :=
    funext (double f n)
  rw [e]
  refine ⟨(hp.add (h.mul_left 2)).add hm,?_⟩
  rw [Summable.tsum_add (hp.add (h.mul_left 2)) hm, Summable.tsum_add hp (h.mul_left 2),
    tsum_mul_left]
  have he (a : ℤ) : (∑' i, gap f n (i+a)) = ∑' i, gap f n i :=
    (Equiv.addRight a).tsum_eq _
  rw [he,he]
  ring

end
end Ledger.Bend
