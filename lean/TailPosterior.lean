import TailContraction

/- Uniform samples from a common cell. The total mass is the original sample count. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace TailPosterior
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open TailCoding TailContraction

variable {u : Ω → B} {w : Ω → C} {x z : Ω → ℤ} {R S t : ℕ} {e γ τ δ : ℝ}

def joined (s : Finset Ω) (p : Ω → A) (g : Ω → Ω → ℝ) : ℝ :=
  ∑ a ∈ s.image p, (∑ i ∈ cell s p a, ∑ j ∈ cell s p a, g i j) / (cell s p a).card

lemma cell_pos {a : A} (ha : a ∈ s.image p) : (0 : ℝ) < (cell s p a).card := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  exact co_pos hi p

lemma joined_left (s : Finset Ω) (p : Ω → A) (f : Ω → ℝ) :
    joined s p (fun i _ => f i) = ∑ i ∈ s, f i := by
  unfold joined
  rw [← by_cells s p f]
  apply sum_congr rfl
  intro a ha
  simp only [sum_const,nsmul_eq_mul,← mul_sum]
  exact mul_div_cancel_left₀ _ (cell_pos ha).ne'

lemma joined_swap (s : Finset Ω) (p : Ω → A) (g : Ω → Ω → ℝ) :
    joined s p (fun i j => g j i) = joined s p g := by
  unfold joined
  apply sum_congr rfl
  intro a _
  rw [sum_comm]

lemma joined_right (s : Finset Ω) (p : Ω → A) (f : Ω → ℝ) :
    joined s p (fun _ j => f j) = ∑ i ∈ s, f i :=
  (joined_swap s p (fun i _ => f i)).trans (joined_left s p f)

lemma joined_const (s : Finset Ω) (p : Ω → A) (t : ℝ) :
    joined s p (fun _ _ => t) = s.card * t := by
  rw [joined_left s p (fun _ => t),sum_const,nsmul_eq_mul]

lemma joined_add (s : Finset Ω) (p : Ω → A) (f g : Ω → Ω → ℝ) :
    joined s p (fun i j => f i j + g i j) = joined s p f + joined s p g := by
  simp only [joined,sum_add_distrib,add_div]

lemma joined_mul (s : Finset Ω) (p : Ω → A) (f : Ω → Ω → ℝ) (c : ℝ) :
    joined s p (fun i j => c * f i j) = c * joined s p f := by
  simp only [joined,← mul_sum,mul_div_assoc]

lemma joined_mono {f g : Ω → Ω → ℝ} (h : ∀ i ∈ s, ∀ j ∈ s, p i = p j → f i j ≤ g i j) :
    joined s p f ≤ joined s p g := by
  apply sum_le_sum
  intro a ha
  apply div_le_div_of_nonneg_right _ (cell_pos ha).le
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  exact h i (cell_iff.mp hi).1 j (cell_iff.mp hj).1
    ((cell_iff.mp hi).2.trans (cell_iff.mp hj).2.symm)

lemma joined_sum {ι : Type} (s : Finset Ω) (p : Ω → A) (F : Finset ι)
    (f : ι → Ω → Ω → ℝ) :
    (∑ t ∈ F, joined s p (f t)) = joined s p (fun i j => ∑ t ∈ F, f t i j) := by
  unfold joined
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_div, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_comm

lemma joined_triangle (s : Finset Ω) (p : Ω → A) (z : Ω → ℤ) :
    joined s p (fun i j => (Int.natAbs (z i - z j) : ℝ)) ≤
      2 * ∑ i ∈ s, ((z i).natAbs : ℝ) := by
  calc
    _ ≤ joined s p (fun i j => ((z i).natAbs + (z j).natAbs : ℝ)) := by
      apply joined_mono
      intro i _ j _ _
      exact_mod_cast (show (z i - z j).natAbs ≤ (z i).natAbs + (z j).natAbs by omega)
    _ = _ := by
      rw [joined_add s p (fun i _ => ((z i).natAbs : ℝ)) (fun _ j => ((z j).natAbs : ℝ)),
        joined_left,joined_right,two_mul]

def different (y : Ω → Signs) (i j : Ω) : ℝ :=
  if y i = y j then 0 else 1

lemma one_guess (s : Finset Ω) (y : Ω → Signs) (j : Ω) (hδ : 0 < δ) :
    ent s y ≤ 9*δ*s.card + δ⁻¹ * ∑ i ∈ s, different y i j := by
  apply le_trans (prediction s y (y j) δ hδ.le (by intros; exact hδ))
  have hh : (Fintype.card Signs : ℝ) = 9 := by norm_num [Signs]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hh,mul_comm _ (9*δ),mul_sum]
  refine add_le_add le_rfl ?_
  apply sum_le_sum
  intro i _
  unfold different
  split
  · simp
  · have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hδ)
    rw [Real.log_inv] at h
    linarith

lemma all_guesses (s : Finset Ω) (y : Ω → Signs) (hs : 0 < (s.card : ℝ)) (hδ : 0 < δ) :
    ent s y ≤ 9*δ*s.card + δ⁻¹ * ((∑ i ∈ s, ∑ j ∈ s, different y i j) / s.card) := by
  have hh := sum_le_sum (s := s) (fun j _ => one_guess s y j hδ)
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm] at hh
  apply le_of_mul_le_mul_left _ hs
  apply hh.trans_eq
  field_simp

theorem information_from_disagreement (s : Finset Ω) (p : Ω → A) (y : Ω → Signs)
    (hδ : 0 < δ) :
    info s y p ≤ 9*δ*s.card + δ⁻¹ * joined s p (different y) := by
  rw [← cells_ent]
  apply le_trans (sum_le_sum fun a ha => all_guesses (cell s p a) y (cell_pos ha) hδ)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have ht : ∑ a ∈ s.image p, ((cell s p a).card : ℝ) = s.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using by_cells s p (fun _ => (1:ℝ))
  rw [ht]
  exact le_rfl

def wall (x y : ℤ) (t : ℕ) :=
  if min x y ≤ (t:ℤ) ∧ (t:ℤ) < max x y then (t:ℤ) else -(t:ℤ)-1

lemma at_wall {x y : ℤ} {t : ℕ} (h : signAt t x ≠ signAt t y) :
    min x y ≤ wall x y t ∧ wall x y t < max x y := by
  unfold signAt at h
  unfold wall
  split_ifs at * <;> omega

lemma filter_fact {b : Ω → Prop} (h : i ∈ s.filter b) : b i := (mem_filter.mp h).2

lemma count_one (R : ℕ) (x y : ℤ) :
    mass (range R) (fun t => signAt t x ≠ signAt t y) ≤ ((x-y).natAbs : ℝ) := by
  rw [mass_card]
  apply Nat.cast_le.mpr
  rw [← card_range (x-y).natAbs]
  apply card_le_card_of_injOn (fun t => (wall x y t - min x y).toNat)
  · intro t ht
    have hh := at_wall (filter_fact (b := fun t => signAt t x ≠ signAt t y) (s := range R) (i := t) ht)
    apply mem_range.mpr
    dsimp only
    omega
  · intro t ht k hk he
    have h1 := at_wall (filter_fact (b := fun t => signAt t x ≠ signAt t y) (s := range R) (i := t) ht)
    have h2 := at_wall (filter_fact (b := fun t => signAt t x ≠ signAt t y) (s := range R) (i := k) hk)
    dsimp only at he
    have : wall x y t = wall x y k := by omega
    unfold wall at this
    split_ifs at this <;> omega

def compareAt (x z : Ω → ℤ) (t : ℕ) := pair (trit t x) (trit t z)

lemma count_both (R : ℕ) (x z : Ω → ℤ) (i j : Ω) :
    (∑ t ∈ range R, different (compareAt x z t) i j) ≤
      ((x i - x j).natAbs + (z i - z j).natAbs : ℝ) := by
  apply le_trans _ (add_le_add (count_one R (x i) (x j)) (count_one R (z i) (z j)))
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro t _
  simp only [different,compareAt,pair,trit,Prod.mk.injEq,bit,weight]
  split_ifs <;> norm_num1
  all_goals tauto

def apart (R : ℕ) (τ : ℝ) (z : Ω → ℤ) (i j : Ω) : ℝ :=
  if τ * R ≤ ((z i - z j).natAbs : ℝ) then 1 else 0

lemma pair_count (R : ℕ) (hτ : 0 ≤ τ) (hy : x i + z i = x j + z j) :
    (∑ t ∈ range R, different (compareAt x z t) i j) ≤
      2 * τ * R + R * apart R τ z i j := by
  unfold apart
  split
  · rw [mul_one]
    apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ ≤ ∑ _t ∈ range R, (1 : ℝ) := by
        apply sum_le_sum
        intro _ _
        unfold different
        split <;> norm_num
      _ = _ := by simp
  · rename_i hn
    rw [mul_zero, add_zero]
    apply (count_both R x z i j).trans
    rw [show (x i-x j).natAbs = (z i-z j).natAbs by omega]
    linarith

lemma disagreement_sum (R : ℕ) (hτ : 0 ≤ τ) (hy : det s p (fun i => x i + z i)) :
    (∑ t ∈ range R, joined s p (different (compareAt x z t))) ≤
    s.card * (2 * τ * R) + R * joined s p (apart R τ z) := by
  rw [joined_sum s p (range R) (fun t => different (compareAt x z t))]
  apply le_trans (joined_mono (g := fun i j => 2*τ*R + R * apart R τ z i j)
    (fun i hi j hj e => pair_count R hτ (hy i hi j hj e)))
  rw [joined_add s p (fun _ _ => 2*τ*R) (fun i j => (R:ℝ) * apart R τ z i j),
      joined_const,joined_mul]

theorem separation (hR : 0 < R) (hδ : 0 < δ) (he : 0 < e) (hdef : 100 * δ ≤ e*γ)
    (hγ : ∀ t < R, γ * s.card < mass s (outside t x) + mass s (outside t z))
    (hy : det s p (fun i => x i + z i)) (cx : centered s u x) (cz : centered s w z)
    (hc : Cuts s p u w x z e) :
    δ^2 * s.card ≤ joined s p (apart R (δ^2) z) := by
  have step : ∀ t ∈ range R, e * (γ * s.card) ≤
      3 * (9 * δ * s.card + δ⁻¹ * joined s p (different (compareAt x z t))) := by
    intro t ht
    have hlow : γ * s.card ≤ joint s u w t x z :=
      (hγ t (mem_range.mp ht)).le.trans (add_le_add (mass_le_cost ..) (mass_le_cost ..))
    exact (mul_le_mul_of_nonneg_left hlow he.le).trans
      ((cut_bound he.le cx cz hc le_rfl).trans (mul_le_mul_of_nonneg_left
        (information_from_disagreement s p (compareAt x z t) hδ) (by norm_num)))
  have hab := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,← mul_sum,sum_add_distrib,
    sum_const,nsmul_eq_mul,card_range,← mul_sum] at hab
  have hd := disagreement_sum R (sq_nonneg δ) hy
  by_contra! hb
  have hu := hd.trans_lt (add_lt_add_right
    (mul_lt_mul_of_pos_left hb (Nat.cast_pos.mpr hR)) _)
  have he' := mul_le_mul_of_nonneg_right hdef
    (Nat.cast_nonneg (α := ℝ) s.card)
  have htot := hab.trans_lt (mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_left hu (inv_pos.mpr hδ)) _) (by norm_num : (0:ℝ)<3))
  field_simp at htot
  linarith only [he',htot,show (0:ℝ) ≤ δ * s.card by positivity]

lemma quantile (hg : 0 ≤ γ) (s : Finset Ω) (x z : Ω → ℤ) :
    ∃ R : ℕ, mass s (outside R x) + mass s (outside R z) ≤ γ * s.card ∧
      ∀ t < R, γ * s.card < mass s (outside t x) + mass s (outside t z) := by
  have h : ∃ R : ℕ, mass s (outside R x) + mass s (outside R z) ≤ γ * s.card := by
    obtain ⟨T,hT⟩ := cutoff s x z
    refine ⟨T,le_trans (le_of_eq ?_) (show (0:ℝ) ≤ γ * s.card by positivity)⟩
    unfold mass
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro i hi
    rw [bit_false (show ¬outside T x i from not_lt.mpr (hT i hi).1),
        bit_false (show ¬outside T z i from not_lt.mpr (hT i hi).2),add_zero]
  exact ⟨Nat.find h,Nat.find_spec h,fun _ ht => not_le.mp (Nat.find_min h ht)⟩

def distance (z : Ω → ℤ) (i j : Ω) : ℝ := (z i - z j).natAbs

lemma pointwise_bound (s : Finset Ω) (p : Ω → A) (z : Ω → ℤ) (hi : i ∈ s) (hj : j ∈ s)
    (he : p i = p j) :
    distance z i j / co s p i ≤ joined s p (distance z) := by
  let g := distance z
  have h0 : ∀ i j, 0 ≤ g i j := fun _ _ => Nat.cast_nonneg _
  have hpos : ∀ a, 0 ≤ ∑ i ∈ cell s p a, ∑ j ∈ cell s p a, g i j :=
    fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => h0 _ _
  have h2 : ∀ k ∈ cell s p (p i), 0 ≤ ∑ j ∈ cell s p (p i), g k j :=
    fun _ _ => sum_nonneg fun _ _ => h0 _ _
  have h3 := single_le_sum h2 (show i ∈ cell s p (p i) from cell_iff.mpr ⟨hi,rfl⟩)
  have h4 := single_le_sum (s := cell s p (p i)) (f := g i)
    (fun _ _ => h0 _ _) (cell_iff.mpr ⟨hj,he.symm⟩)
  apply le_trans (div_le_div_of_nonneg_right (h4.trans h3) (co_pos hi p).le)
  unfold joined
  exact single_le_sum (fun a _ => div_nonneg (hpos a) (Nat.cast_nonneg (cell s p a).card))
    (mem_image_of_mem p hi)

lemma zero_radius (s : Finset Ω) (p : Ω → A) (z : Ω → ℤ) (D : ℝ)
    (h : joined s p (distance z) ≤ D * R)
    (hi : i ∈ s) (hj : j ∈ s) (he : p i = p j) (hr : R = 0) : z i = z j := by
  rw [hr, Nat.cast_zero, mul_zero] at h
  have v := (pointwise_bound s p z hi hj he).trans h
  by_contra hn
  have hp : 0 < (z i - z j).natAbs := by omega
  exact not_lt.mpr v (div_pos (Nat.cast_pos.mpr hp) (co_pos hi p))

structure Variation (s : Finset Ω) (p : Ω → A) (z : Ω → ℤ) (D τ : ℝ) (R : ℕ) : Prop where
  avg : joined s p (distance z) ≤ D * R * s.card
  spread : 0 < R → τ * s.card ≤ joined s p (apart R τ z)
  exactZero : R = 0 → det s p z

lemma transport {z' : Ω → ℤ} {D : ℝ} (v : Variation s p z D τ R)
    (h : ∀ i ∈ s, ∀ j ∈ s, p i = p j → z' i - z' j = z i - z j) :
    Variation s p z' D τ R := by
  constructor
  · apply le_trans _ v.avg
    apply joined_mono
    intro i hi j hj e
    simp only [distance,h i hi j hj e,le_refl]
  · intro hr
    apply le_trans (v.spread hr)
    apply joined_mono
    intro i hi j hj e
    unfold apart
    rw [h i hi j hj e]
  · intro hr i hi j hj e
    exact sub_eq_zero.mp ((h i hi j hj e).trans (sub_eq_zero.mpr (v.exactZero hr i hi j hj e)))

theorem at_quantile {D E : Type} {X : Ω → D} {Z : Ω → E} {L : ℝ} {K : ℕ}
    (hi : Indep s X Z)
    (hu : det s X u) (hw : det s Z w) (hx : det s X x) (hz : det s Z z)
    (hxu : det s p u) (hzw : det s p w) (hy : det s p (fun i => x i + z i))
    (cx : centered s u x) (cz : centered s w z) (hc : Cuts s p u w x z e)
    (he : 0 < e) (hlarge : 2000 ≤ L*e) (hL : 1 ≤ L)
    (hγ : 0 < γ) (hg : γ ≤ Real.exp (-L) / L^2) (hK : L^2 ≤ K)
    (hδ : 0 < δ) (hd : 100 * δ ≤ e*γ) :
    ∃ R : ℕ, Variation s p z (28*K) (δ^2) R := by
  obtain ⟨r,hr,hr'⟩ := quantile hγ.le s x z
  have hm := moment_of_quantile hi hu hw hx hz hxu hzw hy cx cz hc hr he hlarge hL hg hK
  have hsum : ∑ i ∈ s, ((z i).natAbs : ℝ) ≤ 14 * K * r * s.card := by
    apply le_trans _ hm
    apply sum_le_sum
    intro i _
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hv : joined s p (distance z) ≤ 28*K*r*s.card :=
    (joined_triangle s p z).trans ((mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ)≤2)).trans_eq
      (by ring))
  refine ⟨r,hv,fun h => separation h hδ he hd hr' hy cx cz hc, ?_⟩
  intro hn i h1 j h2 e
  rw [mul_right_comm _ (r:ℝ)] at hv
  exact zero_radius _ _ _ _ hv h1 h2 e hn

end
end TailPosterior
