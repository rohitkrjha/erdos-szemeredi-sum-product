import FiniteInformation

/- A finite, unnormalized cost for events conditional on a partition.
   All logarithms are natural. -/
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace TailWeights
noncomputable section
open Classical Finset FiniteInformation

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
variable {b c : Ω → Prop} {f : Ω → ℝ}

def weight (b : Ω → Prop) (g : Ω → ℝ) (i : Ω) : ℝ := if b i then g i else 0
def bit (b : Ω → Prop) (i : Ω) : ℝ := weight b (fun _ => 1) i
def mass (s : Finset Ω) (b : Ω → Prop) : ℝ := ∑ i ∈ s, bit b i
def prob (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) (i : Ω) : ℝ :=
  mass (blocks s p i) b / co s p i

def price (q : ℝ) : ℝ := 1 - Real.log q
def rate (q : ℝ) : ℝ := q * price q
def fee (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) (i : Ω) : ℝ :=
  weight b (fun j => price (prob s p b j)) i
def cost (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) : ℝ := ∑ i ∈ s, fee s p b i

lemma bit_nonneg (b : Ω → Prop) (i : Ω) : 0 ≤ bit b i := by
  unfold bit weight
  split <;> simp

lemma bit_le_one (b : Ω → Prop) (i : Ω) : bit b i ≤ 1 := by
  unfold bit weight
  split <;> simp

@[simp] lemma bit_true (h : b i) : bit b i = 1 := by simp [bit, weight, h]
@[simp] lemma bit_false (h : ¬ b i) : bit b i = 0 := by simp [bit, weight, h]

lemma mass_card (s : Finset Ω) (b : Ω → Prop) : mass s b = ((s.filter b).card : ℝ) := by
  simp [mass, bit, weight]

lemma mass_nonneg (s : Finset Ω) (b : Ω → Prop) : 0 ≤ mass s b := by
  rw [mass_card]
  positivity

lemma mass_le (s : Finset Ω) (b : Ω → Prop) : mass s b ≤ s.card := by
  rw [mass_card]
  exact_mod_cast card_filter_le s b

lemma mass_pos (hi : i ∈ s) (h : b i) : 0 < mass s b := by
  rw [mass_card]
  exact Nat.cast_pos.mpr (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩⟩)

lemma mass_mono (h : ∀ i ∈ s, b i → c i) : mass s b ≤ mass s c := by
  rw [mass_card, mass_card]
  exact Nat.cast_le.mpr (card_le_card (fun i hi =>
    mem_filter.mpr ⟨(mem_filter.mp hi).1, h i (mem_filter.mp hi).1 (mem_filter.mp hi).2⟩))

lemma prob_nonneg (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) (i : Ω) :
    0 ≤ prob s p b i := div_nonneg (mass_nonneg _ _) (Nat.cast_nonneg _)

lemma prob_le_one (hi : i ∈ s) (p : Ω → A) (b : Ω → Prop) :
    prob s p b i ≤ 1 := (div_le_one (co_pos hi p)).mpr (mass_le _ _)

lemma prob_pos (hi : i ∈ s) (h : b i) (p : Ω → A) :
    0 < prob s p b i :=
  div_pos (mass_pos (cell_iff.mpr ⟨hi,rfl⟩) h) (co_pos hi p)

lemma prob_mono (h : ∀ i ∈ s, b i → c i) (p : Ω → A) (i : Ω) :
    prob s p b i ≤ prob s p c i :=
  div_le_div_of_nonneg_right (mass_mono fun j hj => h j (cell_iff.mp hj).1)
    (Nat.cast_nonneg _)

lemma prob_det (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    det s p (prob s p b) := by
  intro i _ j _ h
  simp only [prob, blocks, co, h]

lemma mean_prob (hf : det s p f) (b : Ω → Prop) :
    ∑ i ∈ s, prob s p b i * f i = ∑ i ∈ s, weight b f i := by
  rw [← by_cells s p, ← by_cells s p]
  apply sum_congr rfl
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  let T := cell s p (p x)
  have hconst : ∀ i ∈ T, f i = f x :=
    fun i hi => hf i (cell_iff.mp hi).1 x hx (cell_iff.mp hi).2
  calc
    _ = ∑ _i ∈ T, prob s p b x * f x := by
      apply sum_congr rfl
      intro i hi
      rw [hconst i hi,prob_det s p b i (cell_iff.mp hi).1 x hx (cell_iff.mp hi).2]
    _ = mass T b * f x := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc]
      change co s p x * (mass T b / co s p x) * f x = _
      rw [mul_div_cancel₀ _ (co_pos hx p).ne']
    _ = _ := by
      unfold mass
      rw [sum_mul]
      apply sum_congr rfl
      intro i hi
      simp [bit,weight,hconst i hi]

lemma sum_prob (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    ∑ i ∈ s, prob s p b i = mass s b := by
  simpa only [mul_one, mass, bit] using mean_prob (s := s) (p := p) (f := fun _ => 1)
    (fun _ _ _ _ _ => rfl) b

lemma price_lower {q : ℝ} (hq : 0 ≤ q) (h : q ≤ 1) : 1 ≤ price q :=
  (le_sub_self_iff _).mpr (Real.log_nonpos hq h)

lemma price_prob (hi : i ∈ s) (p : Ω → A) (b : Ω → Prop) :
    1 ≤ price (prob s p b i) := price_lower (prob_nonneg ..) (prob_le_one hi p b)

lemma rate_mono {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hv : v ≤ 1) :
    rate u ≤ rate v := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [rate, zero_mul]
    exact mul_nonneg h (le_trans zero_le_one (price_lower h hv))
  have hp := hu.trans_le h
  have hq := Real.log_le_sub_one_of_pos (div_pos hp hu)
  rw [Real.log_div hp.ne' hu.ne'] at hq
  have hq' := mul_le_mul_of_nonneg_right hq hu.le
  rw [sub_mul (v/u), div_mul_cancel₀ _ hu.ne'] at hq'
  have hlog := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (Real.log_nonpos hp.le hv)
  unfold rate price
  linarith

lemma bit_le_fee (hi : i ∈ s) (p : Ω → A) (b : Ω → Prop) :
    bit b i ≤ fee s p b i := by
  unfold bit fee weight
  split
  · exact price_prob hi p b
  · rfl

lemma fee_nonneg (hi : i ∈ s) (p : Ω → A) (b : Ω → Prop) :
    0 ≤ fee s p b i := (bit_nonneg _ _).trans (bit_le_fee hi p b)

lemma mass_le_cost (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    mass s b ≤ cost s p b := sum_le_sum fun _ hi => bit_le_fee hi p b

lemma cost_nonneg (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    0 ≤ cost s p b := (mass_nonneg _ _).trans (mass_le_cost s p b)

lemma sum_rate (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    ∑ i ∈ s, rate (prob s p b i) = cost s p b := by
  apply mean_prob (p := p) (f := fun j => price (prob s p b j))
  intro i hi j hj h
  exact congrArg price (prob_det s p b i hi j hj h)

lemma cost_mono (h : ∀ i ∈ s, b i → c i) (p : Ω → A) :
    cost s p b ≤ cost s p c := by
  rw [← sum_rate, ← sum_rate]
  exact sum_le_sum (fun i hi => rate_mono (prob_nonneg ..) (prob_mono h p i) (prob_le_one hi p c))

lemma cost_le (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) :
    cost s p b ≤ s.card := by
  rw [← sum_rate]
  calc
    _ ≤ ∑ _i ∈ s, rate 1 := sum_le_sum fun _ hi =>
      rate_mono (prob_nonneg ..) (prob_le_one hi p b) le_rfl
    _ = _ := by simp [rate,price]

def outside (t : ℕ) (x : Ω → ℤ) : Ω → Prop := fun i => t < (x i).natAbs

def signAt (t : ℕ) (x : ℤ) : Fin 3 :=
  if (t : ℤ) < x then 1 else if x < -(t : ℤ) then 2 else 0

def trit (t : ℕ) (x : Ω → ℤ) : Ω → Fin 3 := fun i => signAt t (x i)

lemma sign_zero (t : ℕ) (x : ℤ) : signAt t x = 0 ↔ x.natAbs ≤ t := by
  unfold signAt
  split_ifs <;> omega

lemma sign_one (t : ℕ) (x : ℤ) : signAt t x = 1 ↔ (t : ℤ) < x := by
  unfold signAt
  split_ifs <;> omega

lemma sign_two (t : ℕ) (x : ℤ) : signAt t x = 2 ↔ x < -(t : ℤ) := by
  unfold signAt
  split_ifs <;> omega

lemma sign_ne (t : ℕ) (x : ℤ) : signAt t x ≠ 0 ↔ t < x.natAbs := by
  rw [ne_eq, sign_zero, not_le]

def centered (s : Finset Ω) (p : Ω → A) (x : Ω → ℤ) : Prop :=
  ∀ i ∈ s, 2 * mass (blocks s p i) (fun j => 0 < x j) ≤ co s p i ∧
           2 * mass (blocks s p i) (fun j => x j < 0) ≤ co s p i

lemma co_joint (s : Finset Ω) (p : Ω → A) (y : Ω → B) (i : Ω) :
    co s (pair p y) i = mass (blocks s p i) (fun j => y j = y i) := by
  rw [co_pair, mass_card]
  rfl

lemma co_half {x : Ω → ℤ} (hc : centered s p x) (hi : i ∈ s) (t : ℕ)
    (he : outside t x i) :
    2 * co s (pair p (trit t x)) i ≤ co s p i := by
  rw [co_joint]
  have h := hc i hi
  change t < (x i).natAbs at he
  by_cases hv : 0 < x i
  · apply le_trans _ h.1
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mass_mono
    intro j _ e
    have hz : signAt t (x j) = 1 :=
      e.trans ((sign_one t (x i)).mpr (by omega))
    have := (sign_one t (x j)).mp hz
    omega
  · apply le_trans _ h.2
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mass_mono
    intro j _ e
    have hz : signAt t (x j) = 2 :=
      e.trans ((sign_two t (x i)).mpr (by omega))
    have := (sign_two t (x j)).mp hz
    omega

lemma co_outside {x : Ω → ℤ} {t : ℕ} (he : outside t x i) (s : Finset Ω) (p : Ω → A) :
    co s (pair p (trit t x)) i ≤ mass (blocks s p i) (outside t x) := by
  rw [co_joint]
  apply mass_mono
  intro j _ h
  exact (sign_ne t (x j)).mp (fun e => (sign_ne t (x i)).mpr he (h.symm.trans e))

theorem cost_trit {x : Ω → ℤ} (hc : centered s p x) (t : ℕ) :
    cost s p (outside t x) ≤ 3 * info s (trit t x) p := by
  unfold cost info vol
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  have hq := co_pos hi p
  have hr := co_pos hi (pair p (trit t x))
  by_cases he : outside t x i
  · have ha := co_half hc hi t he
    have hb := co_outside he s p
    have he' := Real.log_le_sub_one_of_pos (div_pos hr hq)
    have hmax : co s (pair p (trit t x)) i / co s p i ≤ 1/2 :=
      (div_le_iff₀ hq).mpr (by linarith)
    have hlog := Real.log_le_log (div_pos hr hq)
      (div_le_div_of_nonneg_right hb hq.le)
    rw [Real.log_div hr.ne' hq.ne'] at hlog he'
    simp only [fee, weight, ite_eq_left he, price, prob]
    linarith
  · simp only [fee, weight, ite_eq_right he]
    exact mul_nonneg (by norm_num)
      (sub_nonneg.mpr (Real.log_le_log hr (first_det.le_co hi)))

lemma larger_threshold {t t' : ℕ} (h : t ≤ t') (s : Finset Ω) (p : Ω → A) (x : Ω → ℤ) :
    cost s p (outside t' x) ≤ cost s p (outside t x) :=
  cost_mono (fun _ _ he => lt_of_le_of_lt h he) p

lemma rare_price {L q : ℝ} (hp : 0 < q) (ht : q ≤ Real.exp (-L)) :
    L ≤ price q := by
  have h := Real.log_le_log hp ht
  rw [Real.log_exp] at h
  unfold price
  linarith

end
end TailWeights
