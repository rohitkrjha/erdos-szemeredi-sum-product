import ProbeSamples

/- A single multiplicity n works for every list length and every row
dimension in range. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
namespace MatrixSavings
noncomputable section
open Classical Finset IntegerScales ProbeSamples

variable {n d m A s r T J b K N : ℕ} {W θ Λ G : ℝ}

def height (s r A : ℕ) (W : ℝ) := ((s:ℝ)+1) * scale r A W
def fraction (A n : ℕ) := (A:ℝ) / aux A n
def Large (d A n : ℕ) (θ : ℝ) := 1000000*(d:ℝ)*(d+2)*A ≤ n*θ^2

lemma exists_large (d A : ℕ) (h : 0 < θ) : ∃ n : ℕ, 0 < n ∧ Large d A n θ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1000000*(d:ℝ)*(d+2)*A/θ^2)
  exact ⟨n,Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn),
    ((div_lt_iff₀ (by positivity)).mp hn).le⟩

lemma fraction_pos (n : ℕ) (ha : 0 < A) : 0 < fraction A n ∧ fraction A n ≤ 1 := by
  have he := (aux_large A n).2.2
  exact ⟨div_pos (by positivity) (by positivity),
    (div_le_one (by positivity)).mpr (Nat.cast_le.mpr (aux_large A n).1)⟩

lemma height_le (s r : ℕ) (ha : 0 < A) (hw : 0 ≤ W) : W ≤ height s r A W := by
  have h := scale_ge (r := r) ha hw
  exact h.trans (le_mul_of_one_le_left (hw.trans h) (by simp))

lemma ordered {u : Fin N → ℝ} (s r : ℕ) (ha : 0 < A) (hw : 0 ≤ W)
    (h : ∀ i, W ≤ u i) (hu : ∀ i j, i < j → Λ*u i ≤ u j) :
    Separated (fun i => height s r A (u i)) W Λ := by
  refine ⟨fun i => (h i).trans (height_le _ _ ha (hw.trans (h i))),?_⟩
  intro i j hij
  unfold height scale
  rw [← mul_assoc,← mul_assoc,show Λ*((s:ℝ)+1)*(100*(r+1)*A) =
    ((s:ℝ)+1)*(100*(r+1)*A)*Λ by ring,mul_assoc _ Λ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu i j hij) (by positivity)) (by positivity)

lemma equal (J s r A : ℕ) (W : ℝ) :
    (((s+1)*J:ℕ):ℝ) * scale r A W = J*height s r A W := by
  unfold height
  push_cast
  ring

lemma scaled (J s r A n : ℕ) (W : ℝ) :
    (((s+1)*J:ℕ):ℝ) * scale r A W = fraction A n * (J*height s r (aux A n) W) := by
  have h : 0 < (aux A n:ℝ) := Nat.cast_pos.mpr (aux_large A n).2.2
  unfold height fraction scale
  push_cast
  field_simp

lemma gain (hw : 0 ≤ W) (hd : 0 < d) (hn : Large d A n θ)
    (hg : n*θ^2*W ≤ 2*d*G) :
    500000*((d:ℝ)+2)*A*W ≤ G := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*(d:ℝ) by positivity)
  unfold Large at hn
  exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right hn hw).trans hg)

lemma saving (hw : 0 ≤ W) (hd : 0 < d) (hn : Large d A n θ)
    (hg : n*θ^2*W ≤ 2*d*G) (hb : 2 ≤ b) (hj : J ≤ T)
    (hr : r+1 ≤ 130*b*(d+2)) :
    2*(T*scale r A W) ≤ ((b*T-J:ℕ):ℝ)*G := by
  have ht : 2*J ≤ b*T := Nat.mul_le_mul hb hj
  have h1 : (b:ℝ)*T ≤ 2*((b*T-J:ℕ):ℝ) := by exact_mod_cast (by omega : b*T ≤ 2*(b*T-J))
  have h2 : (r:ℝ)+1 ≤ 130*b*(d+2) := by exact_mod_cast hr
  have h3 := gain hw hd hn hg
  have hp : 0 ≤ G := le_trans (by positivity) h3
  unfold scale
  calc
    _ ≤ 2*(T*(100*(130*b*(d+2))*A*W)) := by gcongr
    _ ≤ (b:ℝ)*T/2*(500000*(d+2)*A*W) := by
      nlinarith [show 0 ≤ (b:ℝ)*T*d*A*W by positivity,show 0 ≤ (b:ℝ)*T*A*W by positivity]
    _ ≤ ((b*T-J:ℕ):ℝ)*G := mul_le_mul (by linarith) h3 (by positivity) (by positivity)

lemma saving' (s J : ℕ) (hw : 0 ≤ W) (hd : 0 < d) (hn : Large d A n θ)
    (hg : n*θ^2*W ≤ 2*d*G) (hb : 2 ≤ b) (hr : r+1 ≤ 130*b*(d+2)) :
    2*fraction A n*(J*height s r (aux A n) W) ≤ ((b*((s+1)*J)-J:ℕ):ℝ)*G := by
  rw [mul_assoc,← scaled]
  exact saving hw hd hn hg hb (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hr

lemma digit_ineq (A n K : ℕ) : digits A K ≤ digits (aux A n) K :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (aux_large A n).1) _

lemma label_size (s r : ℕ) {z : ℤ} (hK : 0 < K) (hW : (K:ℝ) ≤ W) (hA : 0 < A)
    (hz : |z| ≤ base W K) : |(z:ℝ)| ≤ Real.exp (3*(height s r A W / K)) := by
  have h : scale r A W ≤ height s r A W :=
    le_mul_of_one_le_left (((Nat.cast_nonneg _).trans hW).trans (scale_ge hA ((Nat.cast_nonneg _).trans hW)))
      (by simp)
  exact (z_bound (r := r) hK hW hA hz).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h (by positivity)) (by norm_num)))

end
end MatrixSavings
