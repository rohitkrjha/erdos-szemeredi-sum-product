import TailWeights

/- Finite conditional coding and comparison of two signs from a known sum. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace TailCoding
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
variable {f y : Ω → B} {a : Ω → ℝ} {b c : Ω → Prop}
abbrev Signs := Fin 3 × Fin 3

/-- A subnormalized or supernormalized code, with a linear price on excess mass. -/
lemma with_slack (s : Finset Ω) (f : Ω → B) (q : B → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (hq : ∀ i ∈ s, 0 < q (f i)) (hs : ∑ y ∈ s.image f, q y ≤ 1 + r) :
    ent s f ≤ ∑ i ∈ s, (r - Real.log (q (f i))) := by
  have hv : 0 < 1 + r := by positivity
  apply le_trans (coding s f (fun y => q y / (1 + r))
    (fun _ hi => div_pos (hq _ hi) hv) (by
      rw [← sum_div]
      exact (div_le_one hv).mpr hs))
  apply sum_le_sum
  intro i hi
  rw [Real.log_div (hq _ hi).ne' hv.ne']
  linarith [Real.log_le_sub_one_of_pos hv]

/-- Code correct guesses for free, with an overhead of one copy of a per-letter
escape weight for each possible letter. -/
lemma prediction [Fintype B] (s : Finset Ω) (f : Ω → B) (y : B) (a : ℝ)
    (ha : 0 ≤ a) (he : ∀ i ∈ s, f i ≠ y → 0 < a) :
    ent s f ≤ ∑ i ∈ s, (Fintype.card B * a + if f i = y then 0 else -Real.log a) := by
  let q : B → ℝ := fun z => if z = y then 1 else a
  have hq : ∀ i ∈ s, 0 < q (f i) := by
    intro i hi
    unfold q
    split
    · exact one_pos
    · exact he i hi ‹_›
  have hmass : ∑ z ∈ s.image f, q z ≤ 1 + Fintype.card B * a := by
    calc
      _ ≤ ∑ z ∈ s.image f, ((if z = y then 1 else 0) + a) := by
        apply sum_le_sum
        intro z _
        unfold q
        split <;> linarith
      _ = (if y ∈ s.image f then 1 else 0) + (s.image f).card * a := by
        rw [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul]
      _ ≤ _ := add_le_add (by split <;> simp)
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) ha)
  apply le_trans (with_slack _ _ q _ (by positivity) hq hmass)
  apply sum_le_sum
  intro i _
  unfold q
  split <;> simp [sub_eq_add_neg]

theorem conditional_prediction [Fintype B] (hy : det s p y) (hd : det s p a)
    (ha : ∀ i ∈ s, 0 ≤ a i) (he : ∀ i ∈ s, f i ≠ y i → 0 < a i) :
    info s f p ≤ ∑ i ∈ s, (Fintype.card B * a i + if f i = y i then 0 else -Real.log (a i)) := by
  rw [← cells_ent, ← by_cells s p]
  apply sum_le_sum
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  have hh : ∀ i ∈ cell s p (p x), y i = y x ∧ a i = a x :=
    fun i hi => ⟨hy i (cell_iff.mp hi).1 x hx (cell_iff.mp hi).2,
                  hd i (cell_iff.mp hi).1 x hx (cell_iff.mp hi).2⟩
  apply le_trans (prediction _ _ (y x) (a x) (ha _ hx) ?_)
  · apply sum_le_sum
    intro i hi
    rw [(hh i hi).1,(hh i hi).2]
  · intro i hi e
    rw [← (hh i hi).2]
    exact he i (cell_iff.mp hi).1 (by rw [(hh i hi).1]; exact e)

lemma small_ent [Fintype B] (g : Ω → B) (ht : s.Nonempty) (hb : Fintype.card B ≤ 2) :
    ent s g ≤ (s.card : ℝ) := by
  have hpos : (0 : ℝ) < (s.image g).card :=
    Nat.cast_pos.mpr (card_pos.mpr (ht.image g))
  have hm : (s.image g).card ≤ 2 := (card_le_univ _).trans hb
  have hl : Real.log ((s.image g).card : ℝ) ≤ 1 :=
    (Real.log_le_sub_one_of_pos hpos).trans (sub_le_iff_le_add.mpr (by norm_num; exact hm))
  exact (ent_size s g).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hl)

lemma binary_on (g : Ω → Bool) (b : Ω → Prop) (hb : det s p b)
    (hf : ∀ i ∈ s, ∀ j ∈ s, p i = p j → ¬ b i → g i = g j) :
    info s g p ≤ mass s b := by
  unfold mass
  rw [← cells_ent, ← by_cells s p]
  apply sum_le_sum
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  let T := cell s p (p x)
  have hh : ∀ i ∈ T, b i = b x :=
    fun i hi => hb i (cell_iff.mp hi).1 x hx (cell_iff.mp hi).2
  by_cases h : b x
  · have hh' : ∑ i ∈ T, bit b i = T.card := by
      calc
        _ = ∑ _i ∈ T, (1 : ℝ) := sum_congr rfl fun i hi => bit_true ((hh i hi).symm ▸ h)
        _ = _ := by simp
    rw [hh']
    exact small_ent g ⟨x,cell_iff.mpr ⟨hx,rfl⟩⟩ (by decide)
  · have hu : det T (null Ω) g := by
      intro i hi j hj _
      have hi' := cell_iff.mp hi
      have hj' := cell_iff.mp hj
      exact hf i hi'.1 j hj'.1 (hi'.2.trans hj'.2.symm) (by rw [hh i hi]; exact h)
    exact (FiniteInformation.zero hu).le.trans (mass_nonneg T b)

def emergency (s : Finset Ω) (p : Ω → A) (b : Ω → Prop) (bad : Ω → Prop) (i : Ω) : ℝ :=
  bit bad i * fee s p b i

lemma emergency_nonneg (hi : i ∈ s) (p : Ω → A) (b bad : Ω → Prop) :
    0 ≤ emergency s p b bad i :=
  mul_nonneg (bit_nonneg _ _) (fee_nonneg hi _ _)

variable {u : Ω → B} {w : Ω → C} {L : ℝ} {dx dz : Ω → Prop}

lemma error_price (hL : 1 ≤ L) (hi : i ∈ s) (hb : b i) (hd : dx i)
    {v : ℝ} (hv : prob s u b i ≤ v) :
    -Real.log (v / (9*L)) ≤ 9*L * emergency s u b dx i := by
  have hL' : 0 < L := by linarith
  have hp := prob_pos hi hb u
  have hv' := hp.trans_le hv
  have hp' := Real.log_nonpos hp.le (prob_le_one hi u b)
  rw [Real.log_div hv'.ne' (by positivity)]
  unfold emergency
  rw [bit_true hd, one_mul]
  simp only [fee, weight, ite_eq_left hb, price]
  have hneg := mul_nonpos_of_nonneg_of_nonpos
    (by linarith : 0 ≤ 9 * L - 1) hp'
  linarith [Real.log_le_log hp hv,Real.log_le_sub_one_of_pos (by positivity : 0 < 9 * L)]

def bill (s : Finset Ω) (u : Ω → B) (b dx : Ω → Prop) :=
  ∑ i ∈ s, emergency s u b dx i

lemma two_sides {z y : Ω → Signs} (hL : 1 ≤ L)
    (hu : det s p u) (hw : det s p w) (hy : det s p y)
    (hf : ∀ i ∈ s, z i ≠ y i → (b i ∧ dx i) ∨ (c i ∧ dz i)) :
    info s z p ≤ (mass s b + mass s c)/L +
      9*L * (bill s u b dx + bill s w c dz) := by
  let v : Ω → ℝ := fun i => prob s u b i + prob s w c i
  let a : Ω → ℝ := fun i => v i / (9*L)
  have hL' : 0 < L := by linarith
  have hd : det s p a := by
    intro i hi j hj e
    unfold a v
    rw [hu.trans (prob_det s u b) i hi j hj e,hw.trans (prob_det s w c) i hi j hj e]
  have hv : ∀ i, 0 ≤ v i := fun _ => add_nonneg (prob_nonneg ..) (prob_nonneg ..)
  have ha : ∀ i ∈ s, 0 ≤ a i := fun _ _ => div_nonneg (hv _) (by positivity)
  have he : ∀ i ∈ s, z i ≠ y i → 0 < a i := by
    intro i hi e
    apply div_pos _ (by positivity)
    rcases hf i hi e with ⟨h,_⟩ | ⟨h,_⟩
    · exact add_pos_of_pos_of_nonneg (prob_pos hi h u) (prob_nonneg ..)
    · exact add_pos_of_nonneg_of_pos (prob_nonneg ..) (prob_pos hi h w)
  apply le_trans (conditional_prediction hy hd ha he)
  rw [sum_add_distrib]
  apply add_le_add
  · unfold a
    rw [← mul_sum,← sum_div,show Fintype.card Signs = 9 by decide]
    norm_num
    unfold v
    rw [sum_add_distrib, sum_prob, sum_prob]
    exact le_of_eq (by field_simp)
  · unfold bill
    rw [← sum_add_distrib, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_add]
    have hx := emergency_nonneg hi u b dx
    have hz := emergency_nonneg hi w c dz
    split
    · positivity
    · rename_i e
      rcases hf i hi e with ⟨h,h'⟩ | ⟨h,h'⟩
      · exact le_add_of_le_of_nonneg
          (error_price hL hi h h' (le_add_of_nonneg_right (prob_nonneg ..)))
          (by positivity)
      · exact le_add_of_nonneg_of_le (by positivity)
          (error_price hL hi h h' (le_add_of_nonneg_left (prob_nonneg ..)))

def boundary (R t : ℕ) (x : ℤ) : Prop :=
  x.natAbs ≤ t + R ∧ t < x.natAbs + R

def failureSide (R t : ℕ) (x z : ℤ) (q θ : ℝ) : Prop :=
  boundary R t x ∨ R < z.natAbs ∨ θ < q

def orient (p q θ : ℝ) (x y : Fin 3) : Bool :=
  if y = 0 then false else if θ < p then true else
    if θ < q then false else decide (x ≠ 0)

def readPair (o : Bool) (y : Fin 3) : Signs :=
  if o then (y,0) else (0,y)

lemma add_stable {R t : ℕ} {x z : ℤ} (hz : z.natAbs ≤ R)
    (hx : ¬ boundary R t x) : signAt t (x+z) = signAt t x := by
  unfold boundary at hx
  unfold signAt
  split_ifs <;> omega

lemma sign_bound {S t : ℕ} {x z : ℤ} (ht : 2*S ≤ t)
    (he : signAt t (x+z) ≠ 0) : S < x.natAbs ∨ S < z.natAbs := by
  rw [sign_ne] at he
  omega

lemma read_zero (o : Bool) : readPair o 0 = (0,0) := by
  unfold readPair
  split <;> rfl

lemma read_error {R S t : ℕ} {x z : ℤ} (p q θ : ℝ) (hR : R ≤ S) (ht : 2*S ≤ t)
    (he : (signAt t x,signAt t z) ≠
      readPair (orient p q θ (signAt t x) (signAt t (x+z))) (signAt t (x+z))) :
    (S < x.natAbs ∧ failureSide R t x z q θ) ∨
    (S < z.natAbs ∧ failureSide R t z x p θ) := by
  by_contra hx
  apply he
  by_cases hu : S < x.natAbs
  · have hu' : ¬ failureSide R t x z q θ := fun e => hx (.inl ⟨hu,e⟩)
    unfold failureSide at hu'
    push Not at hu'
    rw [add_stable hu'.2.1 hu'.1, (sign_zero t z).mpr (by omega)]
    by_cases h : signAt t x = 0
    · rw [h,read_zero]
    have hn : ¬ θ < q := not_lt.mpr hu'.2.2
    unfold orient
    simp only [h, hn, ite_false, ne_eq, not_false_eq_true, decide_true, ite_self]
    rfl
  by_cases hv : S < z.natAbs
  · have hv' : ¬ failureSide R t z x p θ := fun e => hx (.inr ⟨hv,e⟩)
    unfold failureSide at hv'
    push Not at hv'
    rw [add_comm x z,add_stable hv'.2.1 hv'.1,(sign_zero t x).mpr (by omega)]
    have hn : ¬ θ < p := not_lt.mpr hv'.2.2
    simp [orient,readPair,hn]
  · rw [(sign_zero t x).mpr (by omega), (sign_zero t z).mpr (by omega),
        (sign_zero t (x+z)).mpr (by omega), read_zero]

def need (p q θ : ℝ) (y : Fin 3) : Prop :=
  p ≤ θ ∧ q ≤ θ ∧ y ≠ 0

lemma frozen (p q θ : ℝ) (x x' y : Fin 3) (h : ¬ need p q θ y) :
    orient p q θ x y = orient p q θ x' y := by
  by_cases he : y = 0
  · simp [orient,he]
  by_cases hp : θ < p
  · simp [orient,he,hp]
  have hq : θ < q := lt_of_not_ge (fun hq => h ⟨not_lt.mp hp,hq,he⟩)
  simp [orient,he,hp,hq]

lemma need_le (L : ℝ) (hi : i ∈ s) {y : Fin 3}
    (hy : y ≠ 0 → b i ∨ c i) :
    bit (fun j => need (prob s u b j) (prob s w c j) (Real.exp (-L)) y) i * L ≤
      fee s u b i + fee s w c i := by
  by_cases h : need (prob s u b i) (prob s w c i) (Real.exp (-L)) y
  · rw [bit_true (b := fun j => need (prob s u b j) (prob s w c j)
        (Real.exp (-L)) y) h, one_mul]
    rcases hy h.2.2 with hb | hc
    · apply le_add_of_le_of_nonneg _ (fee_nonneg hi _ _)
      simp only [fee, weight, ite_eq_left hb]
      exact rare_price (prob_pos hi hb u) h.1
    · apply le_add_of_nonneg_of_le (fee_nonneg hi _ _) _
      simp only [fee, weight, ite_eq_left hc]
      exact rare_price (prob_pos hi hc w) h.2.1
  · rw [bit_false (b := fun j => need (prob s u b j) (prob s w c j)
        (Real.exp (-L)) y) h, zero_mul]
    exact add_nonneg (fee_nonneg hi _ _) (fee_nonneg hi _ _)

lemma orientation_cost {x y : Ω → Fin 3} (hL : 1 ≤ L)
    (hu : det s p u) (hw : det s p w) (hy : det s p y)
    (he : ∀ i ∈ s, y i ≠ 0 → b i ∨ c i) :
    info s (fun i => orient (prob s u b i) (prob s w c i) (Real.exp (-L)) (x i) (y i)) p ≤
      (cost s u b + cost s w c) / L := by
  let d := fun i => need (prob s u b i) (prob s w c i) (Real.exp (-L)) (y i)
  have hd : det s p d := by
    intro i hi j hj e
    unfold d
    rw [hu.trans (prob_det s u b) i hi j hj e,hw.trans (prob_det s w c) i hi j hj e,
        hy i hi j hj e]
  apply le_trans (binary_on _ d hd ?_)
  · apply (le_div_iff₀ (by linarith : 0 < L)).mpr
    unfold mass cost
    rw [sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    change (if need (prob s u b i) (prob s w c i) (Real.exp (-L)) (y i) then 1 else 0) * L ≤ _
    exact need_le L hi (he i hi)
  · intro i hi j hj e hn
    rw [← hu.trans (prob_det s u b) i hi j hj e,← hw.trans (prob_det s w c) i hi j hj e,
        ← hy i hi j hj e]
    exact frozen _ _ _ _ _ _ hn

variable {x z : Ω → ℤ} {S R t : ℕ}

def issue (s : Finset Ω) (w : Ω → C) (R S t : ℕ) (L : ℝ)
    (x z : Ω → ℤ) (i : Ω) : Prop :=
  failureSide R t (x i) (z i) (prob s w (outside S z) i) (Real.exp (-L))

def penalty (s : Finset Ω) (u : Ω → B) (w : Ω → C) (R S t : ℕ) (L : ℝ)
    (x z : Ω → ℤ) : ℝ :=
  bill s u (outside S x) (issue s w R S t L x z)

def joint (s : Finset Ω) (u : Ω → B) (w : Ω → C) (S : ℕ)
    (x z : Ω → ℤ) : ℝ :=
  cost s u (outside S x) + cost s w (outside S z)

/-- Reading the two trits. The label may contain more than the sum and the two histories. -/
theorem two_trits (hL : 1 ≤ L) (hR : R ≤ S) (ht : 2*S ≤ t)
    (hu : det s p u) (hw : det s p w) (hy : det s p (fun i => x i + z i)) :
    info s (pair (trit t x) (trit t z)) p ≤
      2 * joint s u w S x z / L +
      9*L * (penalty s u w R S t L x z + penalty s w u R S t L z x) := by
  let y := fun i => signAt t (x i + z i)
  have hy' : det s p y := fun i hi j hj e => congrArg (signAt t) (hy i hi j hj e)
  let b := outside S x
  let c := outside S z
  let o := fun i => orient (prob s u b i) (prob s w c i) (Real.exp (-L)) (trit t x i) (y i)
  have ho : info s o p ≤ (cost s u b + cost s w c) / L :=
    orientation_cost hL hu hw hy' (fun _ _ he => sign_bound ht he)
  let g := fun i => readPair (o i) (y i)
  have hg : det s (pair p o) g := by
    intro i hi j hj e
    have h : p i = p j ∧ o i = o j := Prod.mk.inj e
    unfold g
    rw [h.2,hy' i hi j hj h.1]
  have hm : info s (pair (trit t x) (trit t z)) (pair p o) ≤
      (mass s b + mass s c)/L +
      9*L * (penalty s u w R S t L x z + penalty s w u R S t L z x) :=
    two_sides (dx := issue s w R S t L x z) (dz := issue s u R S t L z x)
      hL (first_det.trans hu) (first_det.trans hw) hg
      (fun i _ he => read_error (prob s u b i) (prob s w c i) _ hR ht he)
  apply le_trans (sub_info _ _ o _)
  apply le_trans (add_le_add ho hm)
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by linarith)
  change _ ≤ 2 * (cost s u b + cost s w c)
  linarith [mass_le_cost s u b, mass_le_cost s w c]

end
end TailCoding
