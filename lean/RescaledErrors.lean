import AmplifierComparison

/- Lower and upper real size bounds for nonzero integral arrays and rescaled errors. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S X Y : Type} [Finite X] [Finite Y] {P : Board S X} {p : Tariff S}
  {x y z : X → ℤ} {a b c d : ℝ} {n m k : ℕ}

lemma weight_one (u : x ≠ 0) : 1 ≤ weight x := by
  let := Fintype.ofFinite X
  obtain ⟨i,h⟩ := Function.ne_iff.mp u
  have l : 1 ≤ |(x i:ℝ)| := by
    have e : 1 ≤ |x i| := Int.one_le_abs (show x i ≠ 0 from h)
    exact_mod_cast e
  rw [weight_eq]
  apply le_trans _ (Finset.single_le_sum (f:=fun j => (x j:ℝ)^2) (s:=Finset.univ)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  simpa only [sq_abs] using one_le_pow₀ l (n:=2)

omit [Finite X] in
lemma tensor_nonzero (u : x ≠ 0) (n : ℕ) : tpow x n ≠ 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp u
  refine Function.ne_iff.mpr ⟨fun _ => i,?_⟩
  simp [tpow,show x i ≠ 0 from h]

omit [Finite X] in
lemma Arch.rescale (h : Arch x a) (hm : 0 < m) :
    Arch ((m:ℤ) • x) (log m + a) := by
  rw [Arch,weight_scale,mul_add,Real.exp_add,two_mul (log (m:ℝ)),Real.exp_add,Real.exp_log (by positivity),← sq]
  push_cast
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

lemma Arch.twice (h : Arch x a) (g : Arch y a) : Arch (x+y) (a + log 2) := by
  let v : Bool → X → ℤ := fun b => if b then x else y
  have k : ∀ b ∈ (Finset.univ : Finset Bool), Arch (v b) a := by
    rintro (_|_) _
    · exact g
    exact h
  have i : ((Finset.univ : Finset Bool).card:ℝ) ≤ exp (log 2) := by
    rw [Real.exp_log (by norm_num)]
    simp
  simpa only [Fintype.sum_bool, v, ite_true, Bool.false_eq_true,ite_false] using Arch.sum k i

lemma small_nonzero (hx : x ≠ 0) (hm : 0 < m) (ha : Arch y (log m - c)) (hc : 0 < c)
    (h : (m:ℤ) • x = y + z) : z ≠ 0 := by
  intro e
  rw [e,add_zero] at h
  rw [← h,Arch,weight_scale,mul_sub,Real.exp_sub,two_mul (log (m:ℝ)),Real.exp_add,Real.exp_log (by positivity),← sq] at ha
  push_cast at ha
  exact (not_lt_of_ge ha) (lt_of_lt_of_le
    (div_lt_self (by positivity) (Real.one_lt_exp_iff.mpr (by positivity)))
    (le_mul_of_one_le_right (sq_nonneg _) (weight_one hx)))


end
end Ledger
