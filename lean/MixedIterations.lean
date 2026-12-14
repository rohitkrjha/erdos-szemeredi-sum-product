import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

/- Definitions below follow Levent Alpöge's ErdosSzemeredi.lean statement archive.
   The threshold is a parameter. No statement from that archive is used as a proof. -/

namespace ErdosSzemeredi

noncomputable section

namespace Corollaries.SumProduct

open Finset Module

open scoped Pointwise Classical

def sums {F : Type} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

def prods {F : Type} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

end Corollaries.SumProduct

end

namespace AbcStatement

noncomputable def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

end AbcStatement

noncomputable section

namespace Corollaries.SumProduct.ExplicitConstantsForm

open Finset Module AbcStatement

open scoped Pointwise Classical

def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

def ThreeSets : Prop := SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def ManyTerms : Prop := ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end Corollaries.SumProduct.ExplicitConstantsForm
end
end ErdosSzemeredi

namespace MixedIterations

noncomputable section
open Finset Module ErdosSzemeredi.Corollaries.SumProduct
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm
open scoped Pointwise Classical

variable {F : Type} [Field F]

lemma sums_zero (A : Finset F) : sums 0 A = {0} := by
  ext x
  simp only [sums, mem_image, Fintype.mem_piFinset, mem_singleton]
  constructor
  · rintro ⟨f, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩

lemma sums_succ (j : ℕ) (A : Finset F) : sums (j+1) A = A + sums j A := by
  ext x
  simp only [sums, mem_image, Fintype.mem_piFinset, mem_add]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, ∑ i : Fin j, f i.succ, ⟨fun i => f i.succ, fun i => hf i.succ, rfl⟩,
      (Fin.sum_univ_succ f).symm⟩
  · rintro ⟨y, hy, _, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨Fin.cons y g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using hg i
    · simp [Fin.sum_univ_succ]

lemma sums_mono {A B : Finset F} (h : A ⊆ B) (j : ℕ) :
    sums j A ⊆ sums j B := by
  induction j with
  | zero => simp [sums_zero]
  | succ j ih =>
    rw [sums_succ, sums_succ]
    exact add_subset_add h ih

lemma sums_nonempty {A : Finset F} (h : A.Nonempty) (j : ℕ) :
    (sums j A).Nonempty := by
  induction j with
  | zero => simp [sums_zero]
  | succ j ih =>
    rw [sums_succ]
    exact h.add ih

lemma card_sums_le (A : Finset F) (j : ℕ) : #(sums j A) ≤ #A ^ j := by
  induction j with
  | zero => simp [sums_zero]
  | succ j ih =>
    rw [sums_succ, pow_succ']
    exact card_add_le.trans (Nat.mul_le_mul_left _ ih)

lemma prods_zero (A : Finset F) : prods 0 A = {1} := by
  ext x
  simp only [prods, mem_image, Fintype.mem_piFinset, mem_singleton]
  constructor
  · rintro ⟨f, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp⟩

lemma prods_succ (j : ℕ) (A : Finset F) : prods (j+1) A = A * prods j A := by
  ext x
  simp only [prods, mem_image, Fintype.mem_piFinset, mem_mul]
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨f 0, hf 0, ∏ i : Fin j, f i.succ, ⟨fun i => f i.succ, fun i => hf i.succ, rfl⟩,
      (Fin.prod_univ_succ f).symm⟩
  · rintro ⟨y, hy, _, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨Fin.cons y g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hy
      | succ i => simpa using hg i
    · simp [Fin.prod_univ_succ]

lemma prods_mono {A B : Finset F} (h : A ⊆ B) (j : ℕ) :
    prods j A ⊆ prods j B := by
  induction j with
  | zero => simp [prods_zero]
  | succ j ih =>
    rw [prods_succ, prods_succ]
    exact mul_subset_mul h ih

lemma prods_nonempty {A : Finset F} (h : A.Nonempty) (j : ℕ) :
    (prods j A).Nonempty := by
  induction j with
  | zero => simp [prods_zero]
  | succ j ih =>
    rw [prods_succ]
    exact h.mul ih

lemma card_prods_le (A : Finset F) (j : ℕ) : #(prods j A) ≤ #A ^ j := by
  induction j with
  | zero => simp [prods_zero]
  | succ j ih =>
    rw [prods_succ, pow_succ']
    exact card_mul_le.trans (Nat.mul_le_mul_left _ ih)

lemma prods_zero_free {A : Finset F} (h : (0 : F) ∉ A) (j : ℕ) : (0 : F) ∉ prods j A := by
  induction j with
  | zero => simp [prods_zero]
  | succ j ih =>
    rw [prods_succ]
    intro he
    obtain ⟨x,hx,y,hy,hxy⟩ := mem_mul.mp he
    rcases mul_eq_zero.mp hxy with rfl | rfl
    · exact h hx
    · exact ih hy

lemma chain (u : ℕ → ℝ) (hu : u 0 = 1) {r : ℝ} (hr : 0 ≤ r)
    {h : ℕ} (hs : ∀ i, i < h → r * u i < u (i+1)) :
    r ^ h ≤ u h := by
  induction h with
  | zero => simp [hu]
  | succ h ih =>
    rw [pow_succ']
    exact le_trans (mul_le_mul_of_nonneg_left (ih fun i h' => hs i (by omega)) hr)
      (hs h (by omega)).le

lemma mixed_steps {N₀ : ℕ → ℕ → ℕ} (mixed : SumProductWith N₀)
    {d m h N : ℕ} [NumberField F] (deg : finrank ℚ F ≤ d)
    (A : Finset F) (ha : A.Nonempty) (hz : (0 : F) ∉ A)
    (hh : 1 ≤ h) (hb : #A ^ h ≤ N) (ht : N₀ d m ≤ N) :
    ((#A : ℝ) * (N : ℝ) ^ (-(1 / (m + 1) : ℝ))) ^ h ≤
      max (#(sums h A) : ℝ) (#(prods h A) : ℝ) := by
  let y := (N : ℝ) ^ (-(1 / (m + 1) : ℝ))
  have hr : 0 ≤ (#A : ℝ) * y := by unfold y; positivity
  have hm : 1 ≤ #A := card_pos.mpr ha
  have hb' : ∀ i ≤ h, #A ^ i ≤ N :=
    fun _ hi => (pow_le_pow_right₀ hm hi).trans hb
  have haa : #A ≤ N := by simpa using hb' 1 hh
  by_cases hp : ∀ i, i < h → (#A : ℝ) * y * #(sums i A) < #(sums (i+1) A)
  · exact le_max_of_le_left (chain (fun i => #(sums i A)) (by simp [sums_zero]) hr hp)
  push Not at hp
  obtain ⟨i,hi,hbad⟩ := hp
  apply le_max_of_le_right
  apply chain (fun j => #(prods j A)) (by simp [prods_zero]) hr
  intro j hj
  rw [prods_succ, mul_right_comm]
  rw [sums_succ, mul_right_comm] at hbad
  exact (mixed d m F deg A (sums i A) (prods j A) N ha
    (sums_nonempty ha i) (prods_nonempty ha j) hz (prods_zero_free hz j) haa
    ((card_sums_le A i).trans (hb' i hi.le)) ((card_prods_le A j).trans (hb' j hj.le))
    ht).resolve_left (not_lt.mpr hbad)

def loss (h n : ℕ) := h ^ 2 * (n + 1) - 1

lemma loss_succ {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    loss h n + 1 = h ^ 2 * (n + 1) := by
  unfold loss
  exact Nat.sub_add_cancel (by have : 0 < h := hh; exact Nat.succ_le_of_lt (by positivity))

lemma rpow_identity {x : ℝ} (hx : 0 < x) {h : ℕ} (hh : 1 ≤ h) (n : ℕ) :
    x ^ ((h : ℝ) - 1 / (n + 1)) =
    (x * (x ^ h) ^ (-(1 / (loss h n + 1) : ℝ))) ^ h := by
  have h₀ : (0 : ℝ) < h := by exact_mod_cast (show 0 < h from hh)
  have he : (loss h n : ℝ) + 1 = (h : ℝ) ^ 2 * (n + 1) := by
    exact_mod_cast loss_succ hh n
  rw [mul_pow, ← Real.rpow_natCast_mul hx.le, ← Real.rpow_mul_natCast hx.le,
    ← Real.rpow_natCast x h, ← Real.rpow_add hx, he]
  congr 1
  field_simp
  ring

def transfer (N₀ : ℕ → ℕ → ℕ) (h d n : ℕ) : ℕ :=
  max (2 ^ h) (N₀ d (loss h n))

lemma erase_two {A : Finset F} (ha : 2 ≤ #A) :
    #A ≤ 2 * #(A.erase 0) := by
  by_cases h : (0 : F) ∈ A
  · rw [card_erase_of_mem h]
    omega
  · rw [erase_eq_of_notMem h]
    omega

lemma threshold_small {A : Finset F} (ha : A.Nonempty) (h n c : ℕ) (hc : #A ^ h ≤ c) :
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤
      c * max (#(sums h A) : ℝ) (#(prods h A) : ℝ) := by
  have h1 : (1 : ℝ) ≤ #A := by exact_mod_cast (card_pos.mpr ha : 1 ≤ #A)
  have h2 : (1 : ℝ) ≤ #(sums h A) := by
    exact_mod_cast (card_pos.mpr (sums_nonempty ha h) : 1 ≤ #(sums h A))
  calc
    _ ≤ (#A : ℝ) ^ (h : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 (sub_le_self _ (by positivity))
    _ ≤ (c : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast hc
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (le_max_of_le_left h2)

/-- The cost of iteration is uniform in the field and the set. The mixed estimate
itself is an explicit hypothesis of this theorem. -/
theorem many_of_mixed {N₀ : ℕ → ℕ → ℕ} (mixed : SumProductWith N₀) :
    ManyFoldWith (transfer N₀) := by
  intro h d n hh F _ _ deg A ha
  have hot : 1 ≤ h := by omega
  have hc : 2 ^ h ≤ transfer N₀ h d n := le_max_left _ _
  by_cases ht : N₀ d (loss h n) ≤ #A ^ h
  · by_cases h2 : 2 ≤ #A
    · let S := A.erase 0
      have her : #A ≤ 2 * #S := erase_two h2
      have he : S.Nonempty := card_pos.mp (by omega)
      have hs : S ⊆ A := erase_subset _ _
      have hz : (0 : F) ∉ S := notMem_erase _ _
      let y : ℝ := ((#A ^ h : ℕ) : ℝ) ^ (-(1 / (loss h n + 1) : ℝ))
      have hy : 0 ≤ y := by unfold y; positivity
      have hpos : (0 : ℝ) < #A := by exact_mod_cast card_pos.mpr ha
      have hx : (#A : ℝ) * y ≤ 2 * ((#S : ℝ) * y) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast her) hy
      have hstep : ((#S : ℝ) * y) ^ h ≤
          max (#(sums h S) : ℝ) (#(prods h S) : ℝ) :=
        mixed_steps mixed deg S he hz hot (Nat.pow_le_pow_left (card_le_card hs) _) ht
      have hmax : max (#(sums h S) : ℝ) (#(prods h S) : ℝ) ≤
          max (#(sums h A) : ℝ) (#(prods h A) : ℝ) :=
        max_le_max (by exact_mod_cast card_le_card (sums_mono hs h))
          (by exact_mod_cast card_le_card (prods_mono hs h))
      calc
        _ = ((#A : ℝ) * y) ^ h := by
          rw [rpow_identity hpos hot n]
          simp only [y, Nat.cast_pow]
        _ ≤ (2 * ((#S : ℝ) * y)) ^ h := pow_le_pow_left₀ (by positivity) hx h
        _ = 2 ^ h * ((#S : ℝ) * y) ^ h := mul_pow _ _ _
        _ ≤ _ := mul_le_mul (by exact_mod_cast hc) (hstep.trans hmax)
          (by positivity) (by positivity)
    · exact threshold_small ha h n _ ((Nat.pow_le_pow_left (by omega : #A ≤ 2) h).trans hc)
  · exact threshold_small ha h n _ ((le_of_not_ge ht).trans (le_max_right _ _))

open ErdosSzemeredi.AbcStatement

lemma tower_mono (k : ℕ) {u v : ℕ} (h : u ≤ v) : tower k u ≤ tower k v := by
  induction k with
  | zero => exact h
  | succ n ih =>
    rw [tower, tower]
    exact Nat.pow_le_pow_right (by decide) ih

lemma le_tower (k x : ℕ) : x ≤ tower k x := by
  induction k with
  | zero => rfl
  | succ n ih =>
    rw [tower]
    exact ih.trans Nat.lt_two_pow_self.le

lemma tower_transfer {h : ℕ} (hh : 2 ≤ h) (d n : ℕ) :
    transfer (fun d m => tower 9 (10 ^ 9 * (m + 1) ^ 2 + d)) h d n ≤
    tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1) := by
  unfold transfer
  apply max_le
  · have ha : h ≤ h ^ 4 := by
      simpa using (Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 1 ≤ 4))
    have h1 : h ^ 4 ≤ 10 ^ 9 * h ^ 4 := le_mul_of_one_le_left (by omega) (by decide)
    have h2 : 10 ^ 9 * h ^ 4 ≤ 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 :=
      le_mul_of_one_le_right (by omega) (Nat.succ_le_of_lt (by positivity))
    have h3 : h ≤ 10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1 := by omega
    exact Nat.pow_le_pow_right (by decide) (h3.trans (le_tower 8 _))
  · apply tower_mono
    rw [loss_succ (by omega)]
    apply le_trans _ (Nat.le_add_right _ 1)
    exact le_of_eq (by ring)

/-- This only proves the implication between the archive's two numeric statements. -/
theorem manyTerms_of_threeSets (hs : ThreeSets) : ManyTerms := by
  intro h d n hh F _ _ deg A ha
  have hy := many_of_mixed (N₀ := fun d m => tower 9 (10 ^ 9 * (m + 1) ^ 2 + d))
    hs h d n hh F deg A ha
  exact hy.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast tower_transfer hh d n)
    (by positivity))

end
end MixedIterations
