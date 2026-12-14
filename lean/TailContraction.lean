import TailCoding

/- Independence and discrete averaging at neighboring valuation thresholds. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace TailContraction
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open TailCoding

variable {D E : Type} {X : Ω → D} {Z : Ω → E}
variable {u : Ω → B} {w : Ω → C} {x z : Ω → ℤ} {R S t : ℕ} {L γ θ : ℝ}

def Indep (s : Finset Ω) (X : Ω → D) (Z : Ω → E) : Prop :=
  ∀ a b : Ω → ℝ, det s X a → det s Z b →
    s.card * (∑ i ∈ s, a i * b i) = (∑ i ∈ s, a i) * (∑ i ∈ s, b i)

lemma Indep.symm (h : Indep s X Z) : Indep s Z X := by
  intro a b ha hb
  have e : ∑ i ∈ s, a i * b i = ∑ i ∈ s, b i * a i := sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, h b a hb ha, mul_comm]

lemma Indep.bound (h : Indep s X Z) {a b : Ω → ℝ} (ha : det s X a) (hb : det s Z b)
    (hn : ∀ i ∈ s, 0 ≤ a i) (hc : ∑ i ∈ s, b i ≤ γ * s.card) :
    ∑ i ∈ s, a i * b i ≤ γ * ∑ i ∈ s, a i := by
  rcases eq_empty_or_nonempty s with rfl | hs
  · simp
  apply le_of_mul_le_mul_left _ (by exact Nat.cast_pos.mpr (card_pos.mpr hs) : (0 : ℝ) < s.card)
  rw [h a b ha hb]
  exact (mul_le_mul_of_nonneg_left hc (sum_nonneg hn)).trans_eq (by ring)

lemma det_fee (hu : det s X u) (hx : det s X x) (S : ℕ) :
    det s X (fee s u (outside S x)) := by
  intro i hi j hj e
  have hh : prob s u (outside S x) i = prob s u (outside S x) j :=
    hu.trans (prob_det s u _) i hi j hj e
  simp only [fee,weight,hh]
  have he : outside S x i = outside S x j := by simp [outside,hx i hi j hj e]
  split <;> rename_i h
  · rw [ite_eq_left (he ▸ h)]
  · rw [ite_eq_right (he ▸ h)]

def exceptional (s : Finset Ω) (w : Ω → C) (R S : ℕ) (L : ℝ) (z : Ω → ℤ) (i : Ω) :=
  R < (z i).natAbs ∨ Real.exp (-L) < prob s w (outside S z) i

lemma det_exceptional (hw : det s Z w) (hz : det s Z z) (R S : ℕ) (L : ℝ) :
    det s Z (bit (exceptional s w R S L z)) := by
  intro i hi j hj e
  have hh : prob s w (outside S z) i = prob s w (outside S z) j :=
    hw.trans (prob_det s w _) i hi j hj e
  have he : exceptional s w R S L z i = exceptional s w R S L z j := by
    simp only [exceptional,hh,hz i hi j hj e]
  unfold bit weight
  rw [he]

lemma exceptional_mass (hR : R ≤ S) (hw : mass s (outside R z) ≤ γ * s.card)
    (hL : 1 ≤ L) (hg : γ ≤ Real.exp (-L) / L^2) (w : Ω → C) :
    mass s (exceptional s w R S L z) ≤ (2 / L^2) * s.card := by
  let θ := Real.exp (-L)
  have ht : 0 < θ := Real.exp_pos _
  have h1 : θ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hL' : 0 < L := by linarith
  have h : ∀ i ∈ s, bit (exceptional s w R S L z) i ≤
        bit (outside R z) i + prob s w (outside S z) i / θ := by
    intro i _
    have hq := prob_nonneg s w (outside S z) i
    by_cases he : exceptional s w R S L z i
    · rw [bit_true he]
      rcases he with hu | hv
      · rw [bit_true (show outside R z i from hu)]
        exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_of_le (bit_nonneg ..) ((one_le_div ht).mpr hv.le)
    · rw [bit_false he]
      exact add_nonneg (bit_nonneg ..) (by positivity)
  apply le_trans (sum_le_sum h)
  rw [sum_add_distrib, ← sum_div, sum_prob]
  change mass s (outside R z) + _ ≤ _
  have hh : mass s (outside S z) ≤ γ * s.card :=
    (mass_mono (fun _ _ e => lt_of_le_of_lt hR e)).trans hw
  have hm : γ ≤ 1 / L^2 := hg.trans (div_le_div_of_nonneg_right h1 (sq_nonneg _))
  have hb : γ * s.card / θ ≤ 1 / L^2 * s.card := by
    apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg _)) ht.le)
    change θ / L^2 * (s.card : ℝ) / θ ≤ _
    exact le_of_eq (by field_simp)
  apply le_trans (add_le_add (hw.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)))
    ((div_le_div_of_nonneg_right hh ht.le).trans hb))
  exact le_of_eq (by ring)

def window (S : ℕ) := range (2*S+1)
def level (S k : ℕ) := 2*S+k

lemma wind_pos (S : ℕ) : (0 : ℝ) < (window S).card := by
  simp [window]
  positivity

lemma boundary_mass (S R : ℕ) (v : ℤ) :
    mass (window S) (fun k => boundary R (level S k) v) ≤ (2 : ℝ) * R := by
  rw [mass_card]
  have hm : ((window S).filter (fun k => boundary R (level S k) v)).card ≤
      (range (2*R)).card := by
    apply card_le_card_of_injOn (fun k => level S k + R - v.natAbs)
    · intro k hk
      have hv := (mem_filter.mp hk).2
      unfold boundary at hv
      apply mem_range.mpr
      dsimp only
      omega
    · intro i hi j hj he
      have hv := (mem_filter.mp hi).2
      have hw := (mem_filter.mp hj).2
      unfold boundary level at *
      dsimp only at he
      omega
  rw [card_range] at hm
  exact_mod_cast hm

/-- Account separately for near-boundary errors and errors caused by the other input. -/
lemma count_issues (s : Finset Ω) (w : Ω → C) (R S : ℕ) (L : ℝ) (x z : Ω → ℤ) (i : Ω) :
    (∑ k ∈ window S, bit (issue s w R S (level S k) L x z) i) ≤
      (2 : ℝ) * R + (window S).card * bit (exceptional s w R S L z) i := by
  calc
    _ ≤ ∑ k ∈ window S, (bit (fun k => boundary R (level S k) (x i)) k +
                         bit (exceptional s w R S L z) i) := by
      apply sum_le_sum
      intro k _
      by_cases h : issue s w R S (level S k) L x z i
      · rw [bit_true h]
        rcases h with h | h
        · apply le_add_of_le_of_nonneg _ (bit_nonneg ..)
          exact (bit_true (b := fun k => boundary R (level S k) (x i)) (i := k) h).symm.le
        · exact le_add_of_nonneg_of_le (bit_nonneg ..)
            (bit_true (b := exceptional s w R S L z) (i := i) h).symm.le
      · rw [bit_false h]
        exact add_nonneg (bit_nonneg ..) (bit_nonneg ..)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      exact add_le_add (boundary_mass S R (x i)) le_rfl

lemma mass_window (hL : 1 ≤ L) (hscale : L^2 * R ≤ (S : ℝ)) :
    (2 : ℝ) * R ≤ (window S).card / L^2 := by
  have hL' : 0 < L := by linarith
  apply (le_div_iff₀ (by positivity : 0 < L^2)).mpr
  simp only [window,card_range,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  linarith

theorem penalty_sum (h : Indep s X Z)
    (hu : det s X u) (hw : det s Z w) (hx : det s X x) (hz : det s Z z)
    (hR : R ≤ S) (hout : mass s (outside R z) ≤ γ * s.card)
    (hL : 1 ≤ L) (hg : γ ≤ Real.exp (-L) / L^2)
    (hscale : L^2 * R ≤ (S : ℝ)) :
    (∑ k ∈ window S, penalty s u w R S (level S k) L x z)
      ≤ (window S).card * (3 / L^2) * cost s u (outside S x) := by
  let a := fee s u (outside S x)
  let b := bit (exceptional s w R S L z)
  have ha : ∀ i ∈ s, 0 ≤ a i := fun _ hi => fee_nonneg hi _ _
  have hind : ∑ i ∈ s, a i * b i ≤ (2 / L^2) * cost s u (outside S x) :=
    h.bound (det_fee hu hx S) (det_exceptional hw hz R S L)
      ha (exceptional_mass hR hout hL hg w)
  unfold penalty bill emergency
  rw [sum_comm]
  calc
    _ ≤ ∑ i ∈ s, (((window S).card / L^2) * a i + (window S).card * (a i * b i)) := by
      apply sum_le_sum
      intro i hi
      rw [← sum_mul]
      have h1 := (count_issues s w R S L x z i).trans
        (add_le_add (mass_window hL hscale) le_rfl)
      apply le_trans (mul_le_mul_of_nonneg_right h1 (ha i hi))
      unfold b
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hind (Nat.cast_nonneg _)))
      change (window S).card / L^2 * cost s u (outside S x) + _ ≤ _
      exact le_of_eq (by ring)

variable {e : ℝ}

def Cuts (s : Finset Ω) (p : Ω → A) (u : Ω → B) (w : Ω → C) (x z : Ω → ℤ) (e : ℝ) :=
  ∀ t, e * (info s (trit t x) u + info s (trit t z) w) ≤
    info s (pair (trit t x) (trit t z)) p

lemma joint_nonneg (s : Finset Ω) (u : Ω → B) (w : Ω → C) (S : ℕ) (x z : Ω → ℤ) :
    0 ≤ joint s u w S x z := add_nonneg (cost_nonneg ..) (cost_nonneg ..)

lemma joint_mono (u : Ω → B) (w : Ω → C) (x z : Ω → ℤ) (ht : t ≤ S) :
    joint s u w S x z ≤ joint s u w t x z :=
  add_le_add (larger_threshold ht ..) (larger_threshold ht ..)

lemma cut_bound (he : 0 ≤ e) (hx : centered s u x) (hz : centered s w z)
    (hc : Cuts s p u w x z e) (ht : t ≤ S) :
    e * joint s u w S x z ≤ 3 * info s (pair (trit t x) (trit t z)) p := by
  have h := (joint_mono (s := s) u w x z ht).trans (add_le_add (cost_trit hx t) (cost_trit hz t))
  rw [← mul_add] at h
  exact (mul_le_mul_of_nonneg_left h he).trans (by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hc t) (by norm_num))

theorem avg_info (hi : Indep s X Z)
    (hu : det s X u) (hw : det s Z w) (hx : det s X x) (hz : det s Z z)
    (hxu : det s p u) (hzw : det s p w) (hy : det s p (fun i => x i + z i))
    (hR : R ≤ S) (ho : mass s (outside R x) + mass s (outside R z) ≤ γ * s.card)
    (hL : 1 ≤ L) (hg : γ ≤ Real.exp (-L) / L^2)
    (hscale : L^2 * R ≤ (S : ℝ)) :
    (∑ k ∈ window S, info s (pair (trit (level S k) x) (trit (level S k) z)) p) ≤
      (window S).card * (29 * joint s u w S x z / L) := by
  have hl : 0 < L := by linarith
  have ho1 : mass s (outside R x) ≤ γ * s.card :=
    (le_add_of_nonneg_right (mass_nonneg _ _)).trans ho
  have ho2 : mass s (outside R z) ≤ γ * s.card :=
    (le_add_of_nonneg_left (mass_nonneg _ _)).trans ho
  have hsum := add_le_add
    (penalty_sum hi hu hw hx hz hR ho2 hL hg hscale)
    (penalty_sum hi.symm hw hu hz hx hR ho1 hL hg hscale)
  rw [← sum_add_distrib,← mul_add] at hsum
  apply le_trans (sum_le_sum (fun k _ =>
    two_trits hL hR (show 2*S ≤ level S k from Nat.le_add_right _ _) hxu hzw hy))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity)))
  unfold joint
  exact le_of_eq (by field_simp; ring)

theorem contraction (hi : Indep s X Z)
    (hu : det s X u) (hw : det s Z w) (hx : det s X x) (hz : det s Z z)
    (hxu : det s p u) (hzw : det s p w) (hy : det s p (fun i => x i + z i))
    (cx : centered s u x) (cz : centered s w z) (hc : Cuts s p u w x z e)
    (hR : R ≤ S) (ho : mass s (outside R x) + mass s (outside R z) ≤ γ * s.card)
    (he : 0 < e) (hlarge : 2000 ≤ L*e)
    (hL : 1 ≤ L) (hg : γ ≤ Real.exp (-L) / L^2)
    (hscale : L^2 * R ≤ (S : ℝ)) :
    16 * joint s u w (4*S) x z ≤ joint s u w S x z := by
  have hl : 0 < L := by linarith
  have hlow := sum_le_sum (s := window S) (fun k hk => cut_bound he.le cx cz hc
    (show level S k ≤ 4*S by
      have := mem_range.mp hk
      unfold level
      omega))
  rw [sum_const,nsmul_eq_mul,← mul_sum] at hlow
  have hub := avg_info hi hu hw hx hz hxu hzw hy hR ho hL hg hscale
  have htot := hlow.trans (mul_le_mul_of_nonneg_left hub (show (0:ℝ) ≤ 3 by norm_num))
  rw [mul_left_comm (3:ℝ)] at htot
  have hfin := le_of_mul_le_mul_left htot (wind_pos S)
  rw [← mul_div_assoc] at hfin
  have hfin' := (le_div_iff₀ hl).mp hfin
  linarith only [hfin',mul_le_mul_of_nonneg_right hlarge (joint_nonneg s u w (4*S) x z),
    joint_nonneg s u w (4*S) x z]

def excess (s : Finset Ω) (S : ℕ) (x z : Ω → ℤ) : ℝ :=
  ∑ i ∈ s, (((x i).natAbs - S : ℕ) + ((z i).natAbs - S : ℕ) : ℝ)

lemma one_step (S : ℕ) (x : Ω → ℤ) (i : Ω) :
    (((x i).natAbs - S : ℕ) : ℝ) ≤
      (3:ℝ)*S * bit (outside S x) i + (((x i).natAbs - 4*S : ℕ) : ℝ) := by
  by_cases h : outside S x i
  · rw [bit_true h,mul_one]
    exact_mod_cast (show (x i).natAbs - S ≤ 3*S + ((x i).natAbs - 4*S) by omega)
  · have hh : (x i).natAbs ≤ S := le_of_not_gt h
    rw [Nat.sub_eq_zero_of_le hh,Nat.cast_zero]
    have := bit_nonneg (outside S x) i
    positivity

lemma step_excess (s : Finset Ω) (u : Ω → B) (w : Ω → C) (S : ℕ) (x z : Ω → ℤ) :
    excess s S x z ≤ 3 * S * joint s u w S x z + excess s (4*S) x z := by
  unfold excess joint cost
  rw [← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left
    (add_le_add (bit_le_fee hi u (outside S x)) (bit_le_fee hi w (outside S z)))
    (by positivity : 0 ≤ (3:ℝ)*S)
  linarith only [h,one_step S x i,one_step S z i]

lemma excess_zero {T : ℕ} (hb : ∀ i ∈ s, (x i).natAbs ≤ T ∧ (z i).natAbs ≤ T)
    (h : T ≤ S) : excess s S x z = 0 := by
  unfold excess
  apply sum_eq_zero
  intro i hi
  simp only [Nat.sub_eq_zero_of_le ((hb i hi).1.trans h),
    Nat.sub_eq_zero_of_le ((hb i hi).2.trans h),Nat.cast_zero,add_zero]

lemma cutoff (s : Finset Ω) (x z : Ω → ℤ) :
    ∃ T : ℕ, ∀ i ∈ s, (x i).natAbs ≤ T ∧ (z i).natAbs ≤ T := by
  refine ⟨s.sup (fun i => max (x i).natAbs (z i).natAbs), ?_⟩
  intro i hi
  exact max_le_iff.mp (le_sup (f := fun i => max (x i).natAbs (z i).natAbs) hi)

lemma decay_excess {a : ℕ}
    (hc : ∀ S : ℕ, a ≤ S → 16 * joint s u w (4*S) x z ≤ joint s u w S x z)
    (ha : 0 < a) :
    excess s a x z ≤ 6 * a * joint s u w a x z := by
  obtain ⟨T,hT⟩ := cutoff s x z
  suffices hh : ∀ k S : ℕ, a ≤ S → T ≤ S+k →
        excess s S x z ≤ 6 * S * joint s u w S x z from
    hh T a le_rfl (by omega)
  intro k
  induction k with
  | zero =>
    intro S _ h
    rw [excess_zero hT (by omega)]
    exact mul_nonneg (by positivity) (joint_nonneg ..)
  | succ k ih =>
    intro S hs ht
    apply (step_excess s u w S x z).trans
    have hb := ih (4*S) (by omega) (by omega)
    push_cast at hb
    have hd := mul_le_mul_of_nonneg_left (hc S hs) (Nat.cast_nonneg (α := ℝ) S)
    have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) S) (joint_nonneg s u w S x z)
    linarith only [hb,hd,he]

lemma sum_simple (s : Finset Ω) (x z : Ω → ℤ) (S : ℕ) :
    (∑ i ∈ s, ((x i).natAbs + (z i).natAbs : ℝ)) ≤
    2 * S * s.card + excess s S x z := by
  have hm : (2:ℝ) * S * s.card = ∑ _i ∈ s, (2:ℝ)*S := by
    rw [sum_const, nsmul_eq_mul,mul_comm]
  unfold excess
  rw [hm, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact_mod_cast (show (x i).natAbs + (z i).natAbs ≤
    2*S + ((x i).natAbs-S + ((z i).natAbs-S)) by omega)

lemma decay_moment {a : ℕ}
    (hc : ∀ S : ℕ, a ≤ S → 16 * joint s u w (4*S) x z ≤ joint s u w S x z) :
    (∑ i ∈ s, ((x i).natAbs + (z i).natAbs : ℝ)) ≤ 14 * a * s.card := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have ht := hc 0 le_rfl
    rw [mul_zero] at ht
    have hm : mass s (outside 0 x) + mass s (outside 0 z) ≤ 0 :=
      (add_le_add (mass_le_cost s u _) (mass_le_cost s w _)).trans
        (show joint s u w 0 x z ≤ 0 by linarith)
    have hh : ∀ i ∈ s, (x i).natAbs = 0 ∧ (z i).natAbs = 0 := by
      intro i hi
      constructor
      · by_contra h
        exact (not_lt_of_ge hm) (add_pos_of_pos_of_nonneg
          (mass_pos hi (show outside 0 x i from Nat.pos_of_ne_zero h)) (mass_nonneg _ _))
      · by_contra h
        exact (not_lt_of_ge hm) (add_pos_of_nonneg_of_pos (mass_nonneg _ _)
          (mass_pos hi (show outside 0 z i from Nat.pos_of_ne_zero h)))
    simp only [Nat.cast_zero,mul_zero,zero_mul]
    exact le_of_eq (sum_eq_zero fun i hi => by simp [(hh i hi).1,(hh i hi).2])
  · have hj : joint s u w a x z ≤ (s.card : ℝ) + s.card :=
      add_le_add (cost_le ..) (cost_le ..)
    exact (sum_simple s x z a).trans ((add_le_add le_rfl
      ((decay_excess hc ha).trans (mul_le_mul_of_nonneg_left hj (by positivity)))).trans_eq
        (by ring))

/-- The scale can be any upper quantile with the stated small exceptional mass. -/
theorem moment_of_quantile {K : ℕ} (hi : Indep s X Z)
    (hu : det s X u) (hw : det s Z w) (hx : det s X x) (hz : det s Z z)
    (hxu : det s p u) (hzw : det s p w) (hy : det s p (fun i => x i + z i))
    (cx : centered s u x) (cz : centered s w z) (hc : Cuts s p u w x z e)
    (ho : mass s (outside R x) + mass s (outside R z) ≤ γ * s.card)
    (he : 0 < e) (hlarge : 2000 ≤ L*e)
    (hL : 1 ≤ L) (hg : γ ≤ Real.exp (-L) / L^2)
    (hK : L^2 ≤ K) :
    (∑ i ∈ s, ((x i).natAbs + (z i).natAbs : ℝ)) ≤ 14 * K * R * s.card := by
  rw [mul_assoc (14:ℝ),← Nat.cast_mul]
  apply decay_moment (u := u) (w := w)
  intro S hs
  have hk : (1 : ℝ) ≤ K := (one_le_pow₀ hL).trans hK
  have hr : R ≤ S := (le_mul_of_one_le_left (Nat.zero_le R)
    (by exact_mod_cast hk : 1 ≤ K)).trans hs
  have hscale : L^2 * R ≤ (S : ℝ) :=
    (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg R)).trans (by exact_mod_cast hs)
  exact contraction hi hu hw hx hz hxu hzw hy cx cz hc hr ho he hlarge hL hg hscale

end
end TailContraction
