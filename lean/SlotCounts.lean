import EnergySample

/- Concentration of the weight in the positive slots of every variable.
We use a common temperature and a single cutoff independent of the pattern. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
namespace SlotCounts
noncomputable section
open Classical Finset EnergySample
open Finsupp (weight)

variable {ι : Type} {p s K D B : ℕ}
abbrev Slot (ι : Type) (s : ℕ) := ι × Fin (s+1)
abbrev Expn (ι : Type) (s : ℕ) := Slot ι s →₀ ℕ

def wt (p : ℕ) (r : Slot ι s) := p ^ r.2.val
def energy (p : ℕ) (r : Slot ι s) := r.2.val * wt p r
def idx (i : ι) (j : Fin s) : Slot ι s := (i,j.succ)
def step (p : ℕ) (j : Fin s) := p ^ (j.val+1)
def Z (p : ℕ) (i : ι) (x : Expn ι s) := stat (idx i) (step p) x

def unitSize (s : ℕ) := ⌈4*(s:ℝ)*(harmonic s:ℝ)⌉₊
def temp (p s : ℕ) := 4*(s:ℝ)*(p:ℝ)^s

def Regular (p D : ℕ) (x : Expn ι s) :=
  ∀ i, D ≤ 8*Z p i x ∧ Z p i x ≤ 2*D

lemma harmonic_sum (s : ℕ) :
    ∑ j : Fin s, ((j.val+1:ℕ):ℝ)⁻¹ = (harmonic s:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ((k+1:ℕ):ℝ)⁻¹),harmonic]
  push_cast
  rfl

lemma large_s (L : ℝ) : ∃ s : ℕ, 0 < s ∧ L < (harmonic s:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp L)
  have hn' : Real.exp L < ((n+1+1:ℕ):ℝ) := hn.trans (Nat.cast_lt.mpr (by omega))
  exact ⟨n+1,by omega,(Real.lt_log_iff_exp_lt (by positivity)).mpr hn' |>.trans_le
    (log_add_one_le_harmonic _)⟩

lemma temp_bounds (hs : 0 < s) (h : 1 ≤ (harmonic s:ℝ)) (p : ℕ) :
    temp p s * (harmonic s:ℝ) ≤ ((unitSize s*p^s:ℕ):ℝ) ∧
    ((unitSize s*p^s:ℕ):ℝ) ≤ 2*temp p s * (harmonic s:ℝ) := by
  have hs' : (1:ℝ) ≤ s := Nat.one_le_cast.mpr hs
  have hh : 1 ≤ 4*(s:ℝ)*(harmonic s:ℝ) := by nlinarith
  rw [Nat.cast_mul,Nat.cast_pow]
  unfold temp unitSize
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right (Nat.le_ceil (4*(s:ℝ)*(harmonic s:ℝ)))
      (by positivity : 0 ≤ (p:ℝ)^s)]
  · have hu : (⌈4*(s:ℝ)*(harmonic s:ℝ)⌉₊:ℝ) ≤ 2*(4*(s:ℝ)*(harmonic s:ℝ)) :=
      (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (p:ℝ)^s)]

lemma band {r a : ℕ} {R : ℝ} (hr : 0 < r) (ha : 0 < a)
    (h : 2*(r:ℝ)*a ≤ R) :
    R/2 * (r:ℝ)⁻¹ ≤ a * center R (r*a) ∧
    a * center R (r*a) ≤ R * (r:ℝ)⁻¹ ∧
    var R (r*a) a ≤ 2 * R^2 * (r:ℝ)⁻¹ := by
  have hR : 0 < R := lt_of_lt_of_le (by positivity) h
  obtain ⟨hc,hu,hl⟩ := center_window hR (Nat.mul_pos hr ha)
  rw [Nat.cast_mul,le_div_iff₀ (by positivity)] at hu
  rw [Nat.cast_mul,div_le_iff₀ (by positivity)] at hl
  have hm : a * center R (r*a) ≤ R * (r:ℝ)⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith
  refine ⟨?_,hm,?_⟩
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  have h1 : (1:ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have h2 : a * (center R (r*a)+1) ≤ 2*R := by
    nlinarith [show 0 ≤ (a:ℝ)*(center R (r*a)+1) by positivity]
  calc
    _ = (a * center R (r*a)) * (a * (center R (r*a)+1)) := by unfold var; ring
    _ ≤ (R * (r:ℝ)⁻¹) * (2*R) := mul_le_mul hm h2 (by positivity) (by positivity)
    _ = _ := by ring

lemma band_all (hp : 1 ≤ p) (i : ι) (j : Fin s) :
    let m := (step p j:ℝ) * center (temp p s) (energy p (idx i j))
    temp p s / 2 * ((j.val+1:ℕ):ℝ)⁻¹ ≤ m ∧
    m ≤ temp p s * ((j.val+1:ℕ):ℝ)⁻¹ ∧
    var (temp p s) (energy p (idx i j)) (step p j) ≤
      2 * (temp p s)^2 * ((j.val+1:ℕ):ℝ)⁻¹ := by
  apply band (Nat.succ_pos _) (pow_pos hp (j.val+1))
  have h1 : ((j.val+1:ℕ):ℝ) ≤ s := Nat.cast_le.mpr j.isLt
  have h2 : ((p^(j.val+1):ℕ):ℝ) ≤ (p:ℝ)^s := by
    exact_mod_cast Nat.pow_le_pow_right hp j.isLt
  unfold temp
  exact mul_le_mul (by linarith) h2 (by positivity) (by positivity)

lemma estimates (hp : 1 ≤ p) (hs : 0 < s) (h : 1 ≤ (harmonic s:ℝ)) (i : ι) :
    let M := mean (energy p) (temp p s) (idx i) (step p (s := s))
    let D := ((unitSize s*p^s:ℕ):ℝ)
    D ≤ 4*M ∧ M ≤ D ∧
      (∑ j : Fin s, var (temp p s) (energy p (idx i j)) (step p j)) ≤
        2*(temp p s)^2*(harmonic s:ℝ) := by
  obtain ⟨hl,hu⟩ := temp_bounds hs h p
  have h1 := sum_le_sum (s := univ) (fun j _ => (band_all hp i (j : Fin s)).1)
  have h2 := sum_le_sum (s := univ) (fun j _ => (band_all hp i (j : Fin s)).2.1)
  have h3 := sum_le_sum (s := univ) (fun j _ => (band_all hp i (j : Fin s)).2.2)
  rw [← mul_sum,harmonic_sum] at h1 h2 h3
  refine ⟨?_,h2.trans hl,h3⟩
  dsimp only [mean]
  linarith

variable [Fintype ι]
def box (ι : Type) [Fintype ι] (s B : ℕ) : Expn ι s :=
  Finsupp.equivFunOnFinite.symm fun r => if r.2.val = 0 then 0 else B

lemma box_at (r : Slot ι s) : box ι s B r = if r.2.val = 0 then 0 else B := rfl
def atypical (p D : ℕ) (x : Expn ι s) := ¬Regular p D x

lemma spill {u v D : ℝ} (hd : 0 ≤ D) (hl : D ≤ 4*u) (hu : u ≤ D)
    (hv : D ≤ 8*v → 2*D < v) : D^2 ≤ 64*(v-u)^2 := by
  by_cases h : D ≤ 8*v
  · have hh : D ≤ 8*(v-u) := by linarith [hv h]
    nlinarith only [pow_le_pow_left₀ hd hh 2]
  have hh : D ≤ 8*(u-v) := by linarith
  nlinarith only [pow_le_pow_left₀ hd hh 2]

lemma scaled_lt {R H M D : ℝ} (hr : 0 < R) (hh : 0 < H) (hm : 128*M < H) (hd : R*H ≤ D) :
    64*M*(2*R^2*H) < D^2 := by
  have h1 := mul_lt_mul_of_pos_right hm (show 0 < R^2*H by positivity)
  nlinarith only [h1,pow_le_pow_left₀ (by positivity) hd 2]

lemma adjust {α β : Type} [Fintype β] {e : α → ℕ} {R V : ℝ}
    {N : α →₀ ℕ} {f : β → α} {a : β → ℕ}
    (hr : 0 < R) (hf : Function.Injective f)
    (he : ∀ k, 0 < e (f k)) (ht : ∀ k, mean e R f a ≤ (a k:ℝ) * N (f k))
    (hv : (∑ k, var R (e (f k)) (a k)) ≤ V) :
    ∑ x ∈ Iic N, density e R x * (err e R f a x ^ 2 - V) ≤ 0 := by
  apply le_trans _ (moment (N := N) hr hf he ht)
  apply sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hv) (Real.exp_pos _).le

def sublevel {α : Type} (N : α →₀ ℕ) (e : α → ℕ) (L : ℕ) :=
  (Iic N).filter fun x => weight e x ≤ L

lemma select {α β : Type} [Fintype β] {e : α → ℕ} {R V : ℝ}
    {N : α →₀ ℕ} {f : ι → β → α} {a : β → ℕ} (Bad : (α →₀ ℕ) → Prop)
    (hr : 0 < R) (hs : 64*(K:ℝ)*Fintype.card ι * V < (D:ℝ)^2)
    (hf : ∀ i, Function.Injective (f i))
    (he : ∀ i k, 0 < e (f i k)) (ht : ∀ i k, (D:ℝ) ≤ (a k:ℝ) * N (f i k))
    (hm : ∀ i, let M := mean e R (f i) a
               (D:ℝ) ≤ 4*M ∧ M ≤ D ∧ (∑ k, var R (e (f i k)) (a k)) ≤ V)
    (hb : ∀ x, Bad x → ∃ i, D ≤ 8*stat (f i) a x → 2*D < stat (f i) a x) :
    ∃ L : ℕ, let S := sublevel N e L
             K * (S.filter Bad).card < S.card := by
  refine concentration (N := N) (e := e) hr hs (fun i => err e R (f i) a) ?_ Bad ?_
  · intro i
    exact adjust hr (hf i) (he i) (fun j => (hm i).2.1.trans (ht i j)) (hm i).2.2
  intro x hx
  obtain ⟨i,hi⟩ := hb x hx
  refine ⟨i,?_⟩
  unfold err
  apply spill (Nat.cast_nonneg _) (hm i).1 (hm i).2.1
  exact_mod_cast hi
def grid (ι : Type) [Fintype ι] (s p B L : ℕ) :=
  sublevel (box ι s B) (energy p) L
lemma big_box {i : ι} (j : Fin s) (hp : 1 ≤ p) (hb : D ≤ B) :
    (D:ℝ) ≤ (step p j:ℝ)* (box ι s B (idx i j)) := by
  have h : box ι s B (idx i j) = B := by simp [box_at,idx]
  rw [h,← Nat.cast_mul]
  exact Nat.cast_le.mpr (hb.trans (Nat.le_mul_of_pos_left _
    (pow_pos (show 0 < p from hp) _)))

theorem mostly_regular (hp : 1 ≤ p) (hs : 0 < s) (h : 1 ≤ (harmonic s:ℝ))
    (hh : 128*(K:ℝ)*Fintype.card ι < (harmonic s:ℝ))
    (hd : D = unitSize s*p^s) (hb : D ≤ B) :
    ∃ L : ℕ, let S := grid ι s p B L
             K * (S.filter (atypical p D)).card < S.card := by
  have hr : 0 < temp p s := by unfold temp; positivity
  have h0 := (temp_bounds hs h p).1
  rw [← hd] at h0
  have hh' : 64*(K:ℝ)*Fintype.card ι * (2*(temp p s)^2*(harmonic s:ℝ)) < (D:ℝ)^2 := by
    rw [mul_assoc 64]
    exact scaled_lt hr (by positivity) (by rw [← mul_assoc]; exact hh) h0
  refine select (e := energy p) (N := box ι s B) (a := step p)
    (f := idx) (atypical p D) hr hh' ?_ ?_ ?_ ?_ ?_
  · exact fun i j k he => Fin.succ_injective s (Prod.mk.inj he).2
  · exact fun i j => Nat.mul_pos (Nat.succ_pos _) (pow_pos hp _)
  · exact fun i k => big_box k hp hb
  · intro i
    rw [hd]
    exact estimates hp hs h i
  intro x hx
  unfold atypical Regular at hx
  push Not at hx
  exact hx
end
end SlotCounts
