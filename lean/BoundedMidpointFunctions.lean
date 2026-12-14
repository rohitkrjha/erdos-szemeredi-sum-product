import SegmentHalving

/- Bounded midpoint convexity along an interval and along an entire line. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)


open Filter Topology
variable {G : ℝ → ℝ} {x y c t : ℝ}

lemma dyadic_tail (h : ∀ n : ℕ, x ≤ y + c*((1/2)^n)) : x ≤ y := by
  have e := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have k := tendsto_const_nhds (x:=y) |>.add (e.const_mul c)
  simpa using ge_of_tendsto k (Eventually.of_forall h)

lemma convex_interval (hx : 0 ≤ x) (hy : 0 ≤ y) (l : G 0 ≤ x) (r : G 1 ≤ y)
    (u : ∀ t, 0 ≤ t → t ≤ 1 → G t ≤ c)
    (m : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → G ((a+b)/2) ≤ (G a+G b)/2)
    (h : 0 ≤ t) (k : t ≤ 1) : G t ≤ (1-t)*x+t*y := by
  apply dyadic_tail (c:=c)
  intro n
  induction n generalizing t with
  | zero =>
    rw [pow_zero,mul_one]
    exact (u _ h k).trans (le_add_of_nonneg_left (add_nonneg (mul_nonneg (sub_nonneg.mpr k) hx) (mul_nonneg h hy)))
  | succ n ih =>
    rw [pow_succ]
    rcases le_or_gt t (1/2) with g|g
    · have a := m 0 (2*t) le_rfl (by linarith) (by linarith)
      rw [show (0+2*t)/2 = t by ring] at a
      linarith only [l,a,ih (t:=2*t) (by linarith) (by linarith)]
    have a := m (2*t-1) 1 (by linarith) (by linarith) le_rfl
    rw [show (2*t-1+1)/2 = t by ring] at a
    linarith only [r,a,ih (t:=2*t-1) (by linarith) (by linarith)]

lemma bounded_ray (h : ∀ t, 0 ≤ t → G t ≤ c)
    (m : ∀ t, 0 ≤ t → G t ≤ (G 0 + G (2*t))/2) (ht : 0 ≤ t) : G t ≤ G 0 := by
  apply dyadic_tail (c:=c-G 0)
  intro n
  induction n generalizing t with
  | zero => simpa using h t ht
  | succ n ih =>
    rw [pow_succ]
    linarith only [m _ ht,ih (t:=2*t) (by positivity)]

lemma bounded_line (h : ∀ t, G t ≤ c)
    (m : ∀ x y, G ((x+y)/2) ≤ (G x+G y)/2) (a b : ℝ) : G a = G b := by
  have q (a b : ℝ) : G a ≤ G b := by
    have u := bounded_ray (G:=fun t => G (b+t*(a-b))) (fun _ _ => h _) (by
      intro t _
      simp only [zero_mul,add_zero]
      have k := m b (b+2*t*(a-b))
      rwa [show (b+(b+2*t*(a-b)))/2 = b+t*(a-b) by ring] at k) (t:=1) zero_le_one
    simpa using u
  exact le_antisymm (q a b) (q b a)

end
end Ledger
