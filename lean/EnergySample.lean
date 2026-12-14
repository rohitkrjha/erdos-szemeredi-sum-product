import Mathlib

/- A weighted second-moment argument for choosing a finite energy sublevel.
The exponential weight and discrete integration by parts are adapted from
OpenAI's ABC count argument. Here one slice serves every coordinate and
every change of variables. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
namespace EnergySample
noncomputable section
open Classical Finset
open Finsupp (single weight single_eq_of_ne single_eq_same weight_single sub_add_single_one_cancel)

variable {α : Type} {t u : Finset α} {w e : α → ℕ} {R : ℝ}

def density (e : α → ℕ) (R : ℝ) (x : α →₀ ℕ) := Real.exp (-(weight e x : ℝ) / R)
def center (R : ℝ) (k : ℕ) := (Real.exp (k / R) - 1)⁻¹

lemma balance {k : ℕ} (hr : 0 < R) (hk : 0 < k) :
    (center R k + 1) * Real.exp (-(k:ℝ)/R) = center R k := by
  have h : 1 < Real.exp (k/R) := Real.one_lt_exp_iff.mpr (by positivity)
  rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_eq_iff (Real.exp_pos _).ne']
  unfold center
  linear_combination - inv_mul_cancel₀ (sub_pos.mpr h).ne'

lemma center_window {k : ℕ} (hr : 0 < R) (hk : 0 < k) :
    0 < center R k ∧ center R k ≤ R / k ∧ R / k ≤ center R k + 1 := by
  have hm : 0 < center R k := inv_pos.mpr (sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by positivity)))
  refine ⟨hm,?_,?_⟩
  · rw [← inv_div]
    exact inv_anti₀ (by positivity) (le_sub_iff_add_le.mpr (Real.add_one_le_exp _))
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(k:ℝ)/R))
    (show 0 ≤ center R k+1 by positivity)
  rw [balance hr hk,neg_div] at hh
  rw [div_le_iff₀ (by positivity)]
  field_simp at hh
  linarith

variable {N : α →₀ ℕ} {j : α}
lemma shift (G : (α →₀ ℕ) → ℝ) (hb : ∀ x, x j = 0 → G x = 0)
    (ht : ∀ x, N j < x j → 0 ≤ G x) :
    ∑ x ∈ Iic N, (G x - G (x + single j 1)) ≤ 0 := by
  let f : (α →₀ ℕ) → (α →₀ ℕ) := (· + single j 1)
  have hf : Function.Injective f := fun x y he => add_right_cancel he
  let S := (Iic N).image f
  rw [sum_sub_distrib,sub_nonpos,← sum_image (f := G) hf.injOn]
  calc
    _ = ∑ x ∈ Iic N ∩ S, G x := by
      symm
      apply sum_subset inter_subset_left
      intro x hx hn
      apply hb
      by_contra h
      exact hn (mem_inter.mpr ⟨hx,mem_image.mpr
        ⟨x-single j 1,mem_Iic.mpr (tsub_le_self.trans (mem_Iic.mp hx)),
        sub_add_single_one_cancel h⟩⟩)
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro y hy hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      apply ht
      by_contra! h
      apply hn
      refine mem_inter.mpr ⟨mem_Iic.mpr (fun i => ?_),hy⟩
      by_cases he : i = j
      · exact he.symm ▸ h
      simpa [f,he] using (mem_Iic.mp hx) i

variable {β : Type} [Fintype β]
variable {f : β → α} {a : β → ℕ}
def stat (f : β → α) (a : β → ℕ) (x : α →₀ ℕ) : ℕ := ∑ k, a k * x (f k)
def mean (e : α → ℕ) (R : ℝ) (f : β → α) (a : β → ℕ) :=
  ∑ k, (a k:ℝ)*center R (e (f k))
def err (e : α → ℕ) (R : ℝ) (f : β → α) (a : β → ℕ) (x : α →₀ ℕ) :=
  (stat f a x:ℝ) - mean e R f a

lemma err_step (e : α → ℕ) (R : ℝ) (hf : Function.Injective f)
    (a : β → ℕ) (x : α →₀ ℕ) (k : β) :
    err e R f a (x + single (f k) 1) = err e R f a x + a k := by
  have he : stat f a (x + single (f k) 1) = stat f a x + a k := by
    simp only [stat,Finsupp.add_apply,mul_add,sum_add_distrib]
    rw [sum_eq_single k (f := fun i => a i * single (f k) (1:ℕ) (f i))]
    · simp
    · intro i _ hn
      rw [single_eq_of_ne (hf.ne hn),mul_zero]
    · simp
  rw [err,err,he,Nat.cast_add]
  ring

def var (R : ℝ) (k a : ℕ) := (a:ℝ)^2 * center R k * (center R k + 1)

lemma one_moment (hr : 0 < R) (hf : Function.Injective f) (k : β)
    (he : 0 < e (f k)) (ht : mean e R f a ≤ (a k:ℝ) * N (f k)) :
    ∑ x ∈ Iic N, density e R x *
      ((a k:ℝ) * ((x (f k):ℝ) - center R (e (f k))) * err e R f a x -
        var R (e (f k)) (a k)) ≤ 0 := by
  let j := f k
  let c := center R (e j)
  have hc : 0 < c := (center_window hr he).1
  let G (x : α →₀ ℕ) := density e R x * (c+1) * (a k:ℝ) * (x j:ℝ) *
    (err e R f a x + a k*c)
  have hh : ∀ x : α →₀ ℕ, N j < x j → 0 ≤ G x := by
    intro x hx
    have htop : 0 ≤ err e R f a x := by
      apply sub_nonneg.mpr
      apply ht.trans
      apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx.le) (Nat.cast_nonneg _)).trans
      exact_mod_cast single_le_sum (f := fun i => a i * x (f i)) (fun i _ => Nat.zero_le _)
        (mem_univ k)
    unfold G density
    positivity
  apply le_trans _ (shift (j := j) G (fun x hx => by simp [G,hx]) hh)
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  have hb : density e R (x + single j 1) * (c+1) = density e R x * c := by
    rw [density,density,map_add,weight_single,one_smul,Nat.cast_add,neg_add,add_div,
      Real.exp_add,mul_assoc,mul_comm (Real.exp (-(e j:ℝ)/R)),balance hr he]
  unfold G var
  rw [hb]
  unfold j c
  rw [err_step _ _ hf,Finsupp.add_apply,single_eq_same,Nat.cast_add,Nat.cast_one]
  ring

theorem moment (hr : 0 < R) (hf : Function.Injective f)
    (he : ∀ k, 0 < e (f k)) (ht : ∀ k, mean e R f a ≤ (a k:ℝ) * N (f k)) :
    ∑ x ∈ Iic N, density e R x * (err e R f a x ^ 2 - ∑ k, var R (e (f k)) (a k)) ≤ 0 := by
  have hh := sum_nonpos (s := univ) (fun k _ => one_moment hr hf k (he k) (ht k))
  rw [sum_comm] at hh
  apply le_of_eq_of_le _ hh
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, sum_sub_distrib,← sum_mul]
  have h : ∑ k, (a k:ℝ) * ((x (f k):ℝ) - center R (e (f k))) = err e R f a x := by
    simp only [err,stat,mean,Nat.cast_sum,Nat.cast_mul,mul_sub,sum_sub_distrib]
  rw [h,pow_two]

lemma by_level {γ : Type} (s : Finset γ) (level : γ → ℕ) (score : γ → ℝ)
    (w : ℕ → ℝ) (hw : Antitone w) (h₀ : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ x ∈ s, w (level x) * score x) :
    ∃ L : ℕ, 0 < ∑ x ∈ s with level x ≤ L, score x := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    have hn : s.Nonempty := by
      by_contra! h
      simp [h] at hs
    obtain ⟨b,hb,hm⟩ := s.exists_max_image level hn
    by_cases ht : 0 < ∑ x ∈ s, score x
    · exact ⟨level b,by rw [filter_true_of_mem hm]; exact ht⟩
    let t := s.filter (fun i => level i < level b)
    have hts : t ⊂ s := ⟨filter_subset _ _,fun h => (lt_irrefl _) (mem_filter.mp (h hb)).2⟩
    let v (i : ℕ) := w (min i (level b)) - w (level b)
    have hv : Antitone v := fun _ _ h => sub_le_sub (hw (min_le_min h le_rfl)) le_rfl
    have hv0 : ∀ i, 0 ≤ v i := fun i => sub_nonneg.mpr (hw (min_le_right _ _))
    have hsum : 0 < ∑ x ∈ t, v (level x) * score x := by
      rw [sum_subset hts.1]
      · have he : ∀ x ∈ s, v (level x) * score x =
            w (level x) * score x - w (level b) * score x := by
          intro x hx
          unfold v
          rw [min_eq_left (hm x hx),sub_mul]
        rw [sum_congr rfl he,sum_sub_distrib,← mul_sum]
        exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos (h₀ _) (not_lt.mp ht)).trans_lt hs)
      intro x hx hn
      simp [v,min_eq_right (le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hx,hh⟩))]
    obtain ⟨L,hL⟩ := ih t hts v hv hv0 hsum
    refine ⟨min L (level b - 1),?_⟩
    by_cases h : level b = 0
    · simp [t,h] at hL
    have hh : s.filter (fun i => level i ≤ min L (level b - 1)) =
        t.filter (fun i => level i ≤ L) := by
      ext x
      simp only [t,mem_filter,le_min_iff]
      grind
    rwa [hh]

variable {ι : Type} [Fintype ι]

lemma concentration {K : ℕ} {D V : ℝ} (hr : 0 < R)
    (ht : 64*(K:ℝ)*Fintype.card ι * V < D^2)
    (z : ι → (α →₀ ℕ) → ℝ)
    (hm : ∀ i, ∑ x ∈ Iic N, density e R x * (z i x ^ 2 - V) ≤ 0)
    (Bad : (α →₀ ℕ) → Prop)
    (hb : ∀ x, Bad x → ∃ i, D^2 ≤ 64 * (z i x)^2) :
    ∃ L : ℕ, let S := (Iic N).filter fun x => weight e x ≤ L
             K * (S.filter Bad).card < S.card := by
  let F := fun x => 1 - if Bad x then (K:ℝ) else 0
  let Z := fun x => ∑ i, z i x ^ 2
  let C : ℝ := Fintype.card ι * V
  have hE : ∑ x ∈ Iic N, density e R x * (Z x - C) ≤ 0 := by
    have hh := sum_nonpos (s := univ) (fun i _ => hm i)
    rw [sum_comm] at hh
    apply le_of_eq_of_le _ hh
    exact sum_congr rfl fun x _ => by rw [← mul_sum,sum_sub_distrib]; simp [Z,C]
  have hs (x : α →₀ ℕ) : -64*K * (density e R x * (Z x - C)) <
      D^2 * (density e R x * F x) := by
    have h₀ : 0 < density e R x := Real.exp_pos _
    have ha : 64*(K:ℝ)*C < D^2 := by unfold C; linarith
    have hm : -64*K * (Z x - C) < D^2 * F x := by
      unfold F
      split
      · rename_i h
        obtain ⟨i,hi⟩ := hb x h
        have hx : (z i x)^2 ≤ Z x := single_le_sum (fun i _ => sq_nonneg (z i x)) (mem_univ i)
        nlinarith only [ha,mul_le_mul_of_nonneg_left (show D^2 ≤ 64*Z x by linarith)
          (Nat.cast_nonneg (α := ℝ) K)]
      have hx : 0 ≤ Z x := sum_nonneg (fun i _ => sq_nonneg _)
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hx]
    simpa only [mul_left_comm, mul_assoc, mul_comm] using mul_lt_mul_of_pos_left hm h₀
  have hpos := sum_lt_sum_of_nonempty (show (Iic N).Nonempty from ⟨N,mem_Iic.mpr le_rfl⟩)
    (fun x _ => hs x)
  rw [← mul_sum,← mul_sum] at hpos
  have htot := pos_of_mul_pos_right (lt_of_le_of_lt
    (mul_nonneg_of_nonpos_of_nonpos (by simp) hE) hpos) (sq_nonneg D)
  obtain ⟨L,hL⟩ := by_level (Iic N) (weight e) F (fun k => Real.exp (-(k:ℝ)/R))
    (fun i j h => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (Nat.cast_le.mpr h)) hr.le)) (fun _ => (Real.exp_pos _).le) htot
  refine ⟨L,?_⟩
  unfold F at hL
  rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,
    sub_pos,mul_comm] at hL
  exact_mod_cast hL
end
end EnergySample
