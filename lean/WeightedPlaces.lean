import TailPosterior

/- Select one large conditional support carrying both spread and low average cost. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace WeightedPlaces
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open TailPosterior

variable {V : Type} {D τ ρ θ α β W : ℝ} {R : ℕ}
variable {z : Ω → ℤ} {bad : Ω → Prop}

def Live (s : Finset Ω) (p : Ω → A) (z : Ω → ℤ) (bad : Ω → Prop)
    (R : ℕ) (τ : ℝ) (i : Ω) : Prop :=
  0 < R ∧ ¬ bad i ∧ ∃ j ∈ blocks s p i, ¬bad j ∧ τ * R ≤ distance z i j

def total (S : Finset V) (w : V → ℝ) : ℝ := ∑ v ∈ S, w v

def weight (l : V → ℝ) (r : V → ℕ) (v : V) : ℝ := l v * r v

def energy (S : Finset V) (l : V → ℝ) (f : V → Ω → ℤ) (i j : Ω) :=
  ∑ v ∈ S, l v * distance (f v) i j

def missed (S : Finset V) (w : V → ℝ) (b : V → Ω → Prop) (i : Ω) :=
  ∑ v ∈ S, w v * bit (b v) i

def active (s : Finset Ω) (p : Ω → A) (S : Finset V) (f : V → Ω → ℤ)
    (b : V → Ω → Prop) (r : V → ℕ) (τ : ℝ) (i : Ω) :=
  S.filter fun v => Live s p (f v) (b v) (r v) τ i

variable {f : V → Ω → ℤ} {b : V → Ω → Prop} {r : V → ℕ}
variable {l w : V → ℝ} {S : Finset V}

lemma weight_nonneg (hl : ∀ v ∈ S, 0 ≤ l v) (r : V → ℕ) :
    ∀ v ∈ S, 0 ≤ weight l r v :=
  fun v hv => mul_nonneg (hl v hv) (Nat.cast_nonneg _)

lemma energy_nonneg (hl : ∀ v ∈ S, 0 ≤ l v) (f : V → Ω → ℤ) (i j : Ω) :
    0 ≤ energy S l f i j :=
  sum_nonneg fun v hv => mul_nonneg (hl v hv) (Nat.cast_nonneg _)

lemma missed_nonneg (hw : ∀ v ∈ S, 0 ≤ w v) (b : V → Ω → Prop) (i : Ω) :
    0 ≤ missed S w b i :=
  sum_nonneg fun v hv => mul_nonneg (hw v hv) (bit_nonneg ..)

lemma live_mass (hv : Variation s p z D τ R) (hr : 0 < R)
    (hb : mass s bad ≤ ρ * s.card) :
    (τ-2*ρ) * s.card ≤ mass s (Live s p z bad R τ) := by
  let P := Live s p z bad R τ
  have h : joined s p (apart R τ z) ≤ joined s p (fun i j =>
      bit P i + bit bad i + bit bad j) := by
    apply joined_mono
    intro i _ j hj he
    unfold apart
    split
    next ht =>
      by_cases hi : bad i
      · have h1 : bit bad i = 1 := by simp [bit,TailWeights.weight,hi]
        linarith [bit_nonneg P i,bit_nonneg bad j]
      by_cases hk : bad j
      · have h1 : bit bad j = 1 := by simp [bit,TailWeights.weight,hk]
        linarith [bit_nonneg P i,bit_nonneg bad i]
      have hp : P i := ⟨hr,hi,j,cell_iff.mpr ⟨hj,he.symm⟩,hk,ht⟩
      have h1 : bit P i = 1 := by simp [bit,TailWeights.weight,hp]
      linarith [bit_nonneg bad i,bit_nonneg bad j]
    next => exact add_nonneg (add_nonneg (bit_nonneg ..) (bit_nonneg ..)) (bit_nonneg ..)
  rw [joined_add,joined_add,joined_left,joined_left,joined_right] at h
  change joined s p _ ≤ mass s P + mass s bad + mass s bad at h
  change _ ≤ mass s P
  linarith [hv.spread hr]

lemma active_sum (hv : ∀ v ∈ S, Variation s p (f v) D τ (r v))
    (hl : ∀ v ∈ S, 0 ≤ l v) (hb : ∀ v ∈ S, mass s (b v) ≤ ρ * s.card) :
    (τ-2*ρ) * s.card * total S (weight l r) ≤
      ∑ i ∈ s, total (active s p S f b r τ i) (weight l r) := by
  let P := fun v => Live s p (f v) (b v) (r v) τ
  have he : ∀ i, total (active s p S f b r τ i) (weight l r) =
      ∑ v ∈ S, weight l r v * bit (P v) i := by
    intro i
    simp [total,active,P,bit,TailWeights.weight,sum_filter]
  simp_rw [he]
  rw [sum_comm]
  unfold total
  rw [mul_sum]
  apply sum_le_sum
  intro v hS
  rw [← mul_sum,mul_comm _ (weight l r v)]
  by_cases hr : 0 < r v
  · exact mul_le_mul_of_nonneg_left (live_mass (hv v hS) hr (hb v hS))
      (weight_nonneg hl r v hS)
  · simp [weight,Nat.eq_zero_of_not_pos hr]

lemma energy_sum (hv : ∀ v ∈ S, Variation s p (f v) D τ (r v))
    (hl : ∀ v ∈ S, 0 ≤ l v) :
    joined s p (energy S l f) ≤ D * s.card * total S (weight l r) := by
  unfold energy total
  rw [← joined_sum s p S (fun v i j => l v * distance (f v) i j),mul_sum]
  apply sum_le_sum
  intro v hv'
  rw [joined_mul]
  apply (mul_le_mul_of_nonneg_left (hv v hv').avg (hl v hv')).trans
  exact le_of_eq (by unfold weight; ring)

lemma missed_sum (hw : ∀ v ∈ S, 0 ≤ w v)
    (hb : ∀ v ∈ S, mass s (b v) ≤ ρ*s.card) :
    ∑ i ∈ s, missed S w b i ≤ ρ * s.card * total S w := by
  unfold missed total
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro v hv
  rw [← mul_sum,mul_comm _ (w v)]
  exact mul_le_mul_of_nonneg_left (hb v hv) (hw v hv)

lemma joined_rows {g h : Ω → Ω → ℝ}
    (he : ∀ i ∈ s, ∑ j ∈ blocks s p i, g i j ≤ ∑ j ∈ blocks s p i, h i j) :
    joined s p g ≤ joined s p h := by
  apply sum_le_sum
  intro a _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro i hi
  obtain ⟨hi',rfl⟩ := cell_iff.mp hi
  exact he i hi'

lemma choose_row {a : Ω → ℝ} {g : Ω → Ω → ℝ} {T : ℝ}
    (h : s.card * T + joined s p g < ∑ i ∈ s, a i) :
    ∃ i ∈ s, co s p i * T + ∑ j ∈ blocks s p i, g i j < co s p i * a i := by
  by_contra! hn
  apply h.not_ge
  rw [← joined_left s p,← joined_const s p,← joined_add]
  apply joined_rows
  intro i hi
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  exact hn i hi

lemma keep_half (t : Finset Ω) (g : Ω → ℝ) (hg : ∀ i ∈ t, 0 ≤ g i)
    (h : ∑ i ∈ t, g i ≤ t.card * W) (hW : 0 < W) :
    ∃ u ⊆ t, t.card ≤ 2*u.card ∧ ∀ j ∈ u, g j ≤ 2*W := by
  let P := fun i => g i ≤ 2*W
  let a := t.filter P
  let b := t.filter (fun i => ¬ P i)
  have hb : (b.card:ℝ) * (2*W) ≤ t.card * W := by
    apply le_trans _ h
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show b ⊆ t from filter_subset _ _)
      (fun i hi _ => hg i hi))
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => (not_le.mp (mem_filter.mp hi).2).le
  have hk : 2*b.card ≤ t.card := by
    have h' : 2*(b.card:ℝ) ≤ t.card := le_of_mul_le_mul_right (by linarith) hW
    exact_mod_cast h'
  have hc : a.card + b.card = t.card := card_filter_add_card_filter_not P
  exact ⟨a,filter_subset _ _,by omega,fun _ hi => (mem_filter.mp hi).2⟩

lemma live_nontrivial (h : Live s p z bad R τ i) (hi : i ∈ s) (ht : 0 < τ) :
    co s p i ≠ 1 := by
  obtain ⟨hr,_,j,hj,_,hd⟩ := h
  intro hone
  have hc : (blocks s p i).card = 1 := by
    change ((blocks s p i).card:ℝ) = 1 at hone
    exact_mod_cast hone
  have he := card_le_one.mp hc.le i (cell_iff.mpr ⟨hi,rfl⟩) j hj
  have hp : 0 < τ * R := by positivity
  simp [distance,he] at hd
  exact hp.not_ge hd

lemma nontrivial_of_vol (h : 0 < vol s p) : ∃ i ∈ s, co s p i ≠ 1 := by
  by_contra! he
  apply h.ne'
  exact sum_eq_zero fun i hi => by rw [he i hi,Real.log_one]

lemma zero_weight (h : total S (weight l r) = 0)
    (hl : ∀ v ∈ S, 0 < l v) : ∀ v ∈ S, r v = 0 := by
  have hw := weight_nonneg (fun v hv => (hl v hv).le) r
  intro v hv
  have ht := (sum_eq_zero_iff_of_nonneg hw).mp h v hv
  by_contra hn
  have hp : 0 < weight l r v := mul_pos (hl v hv) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  exact hp.ne' ht

lemma available (hv : ∀ v ∈ S, Variation s p (f v) D τ (r v))
    (hl : ∀ v ∈ S, 0 ≤ l v) (hb : ∀ v ∈ S, mass s (b v) ≤ ρ * s.card)
    (ha : 0 ≤ α) (hc : 0 ≤ β)
    (h : θ + α*D + β*ρ < τ-2*ρ) (hs : (0:ℝ) < s.card)
    (hW : 0 < total S (weight l r)) :
    ∃ i ∈ s, co s p i * (θ * total S (weight l r)) + ∑ j ∈ blocks s p i,
        (α * energy S l f i j + β * missed S (weight l r) b j) <
      co s p i * total (active s p S f b r τ i) (weight l r) := by
  apply choose_row
  apply lt_of_lt_of_le _ (active_sum hv hl hb)
  rw [joined_add,joined_mul,joined_mul,joined_right]
  have h1 := mul_le_mul_of_nonneg_left (energy_sum hv hl) ha
  have h2 := mul_le_mul_of_nonneg_left (missed_sum (weight_nonneg hl r) hb) hc
  have h3 := mul_lt_mul_of_pos_right h (mul_pos hs hW)
  linarith

lemma total_sub {U : Finset V} (h : U ⊆ S) (hw : ∀ v ∈ S, 0 ≤ w v) :
    total U w ≤ total S w :=
  sum_le_sum_of_subset_of_nonneg h (fun i hi _ => hw i hi)

lemma active_subset (s : Finset Ω) (p : Ω → A) (S : Finset V) (f : V → Ω → ℤ)
    (b : V → Ω → Prop) (r : V → ℕ) (τ : ℝ) (i : Ω) :
    active s p S f b r τ i ⊆ S := filter_subset _ _

/-- The retained denominators all live in a single large cell. A place belongs
to the selected set if a spread is witnessed in that cell by two good inputs. -/
theorem extract (hv : ∀ v ∈ S, Variation s p (f v) D τ (r v))
    (hl : ∀ v ∈ S, 0 < l v) (hb : ∀ v ∈ S, mass s (b v) ≤ ρ * s.card)
    (ha : 0 ≤ α) (hc : 0 ≤ β) (ht : 0 < τ) (hθ : 0 < θ)
    (h : θ + α*D + β*ρ < τ-2*ρ) (hp : 0 < vol s p) :
    ∃ i ∈ s, co s p i ≠ 1 ∧
      θ * total S (weight l r) ≤ total (active s p S f b r τ i) (weight l r) ∧
      ∃ t ⊆ blocks s p i, (blocks s p i).card ≤ 2*t.card ∧
        ∀ j ∈ t, α*energy S l f i j + β*missed S (weight l r) b j ≤
          2 * total S (weight l r) := by
  have h0 := fun v hv => (hl v hv).le
  have hw := weight_nonneg h0 r
  let w := weight l r
  let U := active s p S f b r τ
  obtain ⟨k,hk,hk'⟩ := nontrivial_of_vol hp
  have hs : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr ⟨k,hk⟩)
  have ht0 : 0 ≤ total S w := sum_nonneg hw
  rcases ht0.eq_or_lt with he|hW
  · have hr := zero_weight he.symm hl
    refine ⟨k,hk,hk',?_,blocks s p k,Subset.rfl,by omega,?_⟩
    · rw [← he,mul_zero]
      exact sum_nonneg fun v hv => hw v (active_subset _ _ _ _ _ _ _ _ hv)
    intro j hj
    obtain ⟨hj,hjk⟩ := cell_iff.mp hj
    have h1 : energy S l f k j = 0 := by
      apply sum_eq_zero
      intro v hS
      rw [distance,(hv v hS).exactZero (hr v hS) k hk j hj hjk.symm]
      simp
    have h2 : missed S (weight l r) b j = 0 := by
      apply sum_eq_zero
      intro v hS
      simp [weight,hr v hS]
    rw [← he,h1,h2]
    simp
  obtain ⟨i,hi,hh⟩ := available hv h0 hb ha hc h hs hW
  let g : Ω → ℝ := fun j => α*energy S l f i j + β*missed S w b j
  have hg : ∀ j, 0 ≤ g j := fun j => add_nonneg
    (mul_nonneg ha (energy_nonneg h0 f i j)) (mul_nonneg hc (missed_nonneg hw b j))
  have hx : θ*total S w < total (U i) w := by
    apply lt_of_mul_lt_mul_left _ (co_pos hi p).le
    exact lt_of_le_of_lt (le_add_of_nonneg_right (sum_nonneg
      (s := blocks s p i) (fun j _ => hg j))) hh
  have hn : (U i).Nonempty := by
    have hp := (mul_pos hθ hW).trans hx
    apply nonempty_iff_ne_empty.mpr
    intro he
    simp [he,total] at hp
  obtain ⟨v,hv'⟩ := hn
  have hne := live_nontrivial (mem_filter.mp hv').2 hi ht
  refine ⟨i,hi,hne,hx.le,keep_half _ g (fun j _ => hg j) ?_ hW⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (total_sub (active_subset s p S f b r τ i) hw) (co_pos hi p).le)
  exact (le_add_of_nonneg_left (mul_nonneg (co_pos hi p).le
    (mul_pos hθ hW).le)).trans hh.le

end
end WeightedPlaces
