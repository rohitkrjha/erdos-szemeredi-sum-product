import PacketParameters

/- The number of shifts and the outer radii can be chosen after
the digit bound. All later degree factors cancel in the height. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace PacketHeights
noncomputable section
open Classical Finset PacketParameters DyadicPlan MatrixRoutes CommonRoutes
  SignSwitch ProbeConversion
open HubRoutes (highFee height)
open Real (log exp)

variable {ι α I J D : Type} [Fintype ι] [Fintype α] [Fintype D] [DecidableEq D]
  {C r h k n t K : ℕ} {A : J → α → ℤ} {x : I → α → ℤ} {H : I → ℝ} {Z : ℝ}

lemma board_exists (α : Type) [Fintype α] (n : ℕ) :
    ∃ A : Fin (2^Fintype.card α*n) → α → ℤ, Design A := by
  have h : Fintype.card (Fin (2^Fintype.card α*n)) =
      Fintype.card ((α → Bool) × Fin n) := by simp
  exact ⟨_,reindex (symmetry α (Fin n)) (Fintype.equivOfCardEq h)⟩

lemma natural (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

lemma weight (ha : Design A) (j : J) (y : α → ℤ) (w : ℝ)
    (h : ∀ k, |(y k:ℝ)| ≤ exp (3*w)) (hy : log (Fintype.card α) ≤ w)
    [Nonempty α] : ((code A y j).natAbs:ℝ) ≤ exp (4*w) := by
  rw [natural,code,Int.cast_sum]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _k : α, exp (3*w) := by
      refine sum_le_sum fun k _ => ?_
      rcases ha.signs j k with he|he <;> simpa [he] using h k
    _ = Fintype.card α * exp (3*w) := by simp
    _ ≤ exp w * exp (3*w) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact (Real.log_le_iff_le_exp (by positivity)).mp hy
    _ = _ := by rw [← Real.exp_add]; ring_nf

lemma two (n : ℕ) : log ((2:ℝ)^n) = n*log 2 := Real.log_pow _ _

lemma scale (hk : 0 < k) {v : ℝ} (hv : (k:ℝ) ≤ v) :
    ∃ m : ℕ, v ≤ unitSize k m ∧ (unitSize k m:ℝ) ≤ 4*v := by
  have he : ∃ m : ℕ, v ≤ (unitSize k m:ℝ) := by
    obtain ⟨m,hm⟩ := exists_nat_gt v
    refine ⟨m,hm.le.trans (Nat.cast_le.mpr ?_)⟩
    exact (Nat.lt_two_pow_self (n:=m)).le.trans
      ((Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans (Nat.le_mul_of_pos_left _ hk))
  let m := Nat.find he
  refine ⟨m,Nat.find_spec he,?_⟩
  have hv' : 0 < v := (Nat.cast_pos.mpr hk).trans_le hv
  cases hm : m with
  | zero => simp only [unitSize,pow_zero,mul_one]; linarith
  | succ j =>
    have hj : ¬v ≤ (unitSize k j:ℝ) :=
      Nat.find_min he (show j < m by omega)
    rw [show unitSize k (j+1) = unitSize k j * 4 by unfold unitSize; rw [pow_succ,mul_assoc]]
    push_cast
    linarith

lemma reach {z : ℤ} {v : ℝ} (hz : (z.natAbs:ℝ) ≤ exp (4*v))
    (hk : 8*v ≤ k) : z.natAbs ≤ 2^k := by
  have hh : 1 ≤ 2*log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have h : 4*v ≤ (k:ℝ)*log 2 := by nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]
  have h' := hz.trans (Real.exp_le_exp.mpr h)
  rw [← two,Real.exp_log (by positivity)] at h'
  exact_mod_cast h'

def fee (ι : Type) [Fintype ι] (r h : ℕ) :=
  2 * (highFee ι (size ι)*(2^unitSize r h)^4) +
    highFee ι (size ι)*(2^r)^4

lemma pay (ι : Type) [Fintype ι] (r h k : ℕ) :
    amount ι (size ι) r h k ≤ fee ι r h * unitSize (unitSize r h) k := by
  have he : unitSize r h ≤ unitSize (unitSize r h) k :=
    Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  unfold amount height fee
  rw [add_mul,mul_assoc 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _

def budget (ι : Type) [Fintype ι] (C r h : ℕ) :=
  64 * fee ι r h * base C

def floor (α : Type) [Fintype α] (K r h : ℕ) :=
  (K:ℝ) * (1 + log (Fintype.card α) + unitSize r h)

lemma floor_pos (α : Type) [Fintype α] (hk : 0 < K) (r h : ℕ) :
    0 < floor α K r h := by
  have := Real.log_natCast_nonneg (Fintype.card α)
  unfold floor
  positivity

theorem prepare [Nonempty α] (ι : Type) [Fintype ι] 
    (hr : 0 < r) (hk : 0 < K) (ha : Design A)
    (hf : ∀ i, floor α K r h ≤ H i)
    (hx : ∀ i j, |(x i j:ℝ)| ≤ exp (3*(H i/K))) :
    ∃ m : I → ℕ, Available r h m (code A ∘ x) ∧
      ∀ i, (amount ι (size ι) r h (m i):ℝ) ≤ (fee ι r h:ℝ)*(32*(H i/K)) := by
  have hp : 0 < (K:ℝ) := Nat.cast_pos.mpr hk
  have hl := Real.log_natCast_nonneg (Fintype.card α)
  have he (i) : 1 + log (Fintype.card α) + unitSize r h ≤ H i/K := by
    apply (le_div_iff₀ hp).mpr
    rw [mul_comm]
    exact hf i
  obtain ⟨m,hm⟩ := Classical.axiomOfChoice (fun i : I =>
    scale (show 0 < unitSize r h from Nat.mul_pos hr (pow_pos (by decide) _))
      (v:=8*(H i/K)) (by linarith [he i, Nat.cast_nonneg (α:=ℝ) (unitSize r h)]))
  refine ⟨m,fun i j => reach (weight ha j _ _ (hx i) ?_) (hm i).1,fun i => ?_⟩
  · linarith [he i, Nat.cast_nonneg (α:=ℝ) (unitSize r h)]
  refine le_trans (Nat.cast_le.mpr (pay ι r h (m i))) ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (by linarith [(hm i).2]) (Nat.cast_nonneg _)

variable [DecidableEq ι]

lemma exact_fee {v : ℝ} {l : ℕ} (hk : 0 < K) (hn : 0 < n) (hv : 0 ≤ v)
    (hb : (budget ι C r h:ℝ) ≤ Z*K)
    (hl : (l:ℝ) ≤ (fee ι r h:ℝ)*(32*(v/K))) :
    ((l * count ι C t:ℕ):ℝ) ≤ Z * (order ι n t * v)/(4*n) := by
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans ?_
  have hp : 0 < (K:ℝ) := Nat.cast_pos.mpr hk
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  unfold budget at hb
  unfold count rate order
  push_cast at hb ⊢
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ v*(ChartIndex.slots ι:ℝ)*(t:ℝ) by positivity)]

lemma entry {R : Matrix D D ℤ} {l : ℕ} (ha : IntegralArrays.Good l R)
    (i j : D) : |(R i j:ℝ)| ≤ exp l := by
  have he := (single_le_sum (f:=fun j => (R i j).natAbs)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (ha.height i)
  rw [← natural]
  have h : ((R i j).natAbs:ℝ) ≤ 2^l := by exact_mod_cast he
  refine h.trans ((Real.log_le_iff_le_exp (by positivity)).mp ?_)
  rw [two]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

end
end PacketHeights
