/-
  A spread at a single product forces gaps between scales on the other
  side. The same gaps then apply to every product in a rectangle.
  A separate packing argument bounds the number of low-height points
  with a prescribed pattern of local classes, allowing erasures.
-/
import Mathlib
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 2400000
namespace MultiplierLists
noncomputable section
open Classical Finset
def Fits (a b : ℕ → ℤ) (u : ℤ) (m : ℕ) : Prop :=
  ∀ i, i < m → b i + u ≤ a (i+1) ∧ a i ≤ b (i+1) + u

lemma other_gap {a b : ℕ → ℤ} {l h : ℤ} {m i : ℕ}
    (hl : Fits a b l m) (hh : Fits a b h m) (hi : i+1 < m) :
    b i + (h-l) ≤ b (i+2) := by
  have p := (hh i (by omega)).1
  have q := (hl (i+1) hi).2
  change a (i+1) ≤ b (i+2) + l at q
  omega

lemma iter_gap {a b : ℕ → ℤ} {l h : ℤ} {m i : ℕ}
    (hl : Fits a b l m) (hh : Fits a b h m)
    (n : ℕ) (hn : i+2*n ≤ m) :
    b i + (n : ℤ) * (h-l) ≤ b (i+2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have q := other_gap hl hh (i:=i+2*n) (by omega)
    have p := ih (by omega)
    rw [show i+2*(n+1) = i+2*n+2 by omega, Nat.cast_succ, add_mul, one_mul]
    omega

theorem global_precision {a b c : ℕ → ℤ} {l h u : ℤ} (n : ℕ)
    (hl : Fits a b l (2*n+4)) (hh : Fits a b h (2*n+4))
    (hc : Fits c b u (2*n+4)) :
    c 1 + (n : ℤ) * (h-l) ≤ c (2*n+3) ∧ c (2*n+3) ≤ b (2*n+4) + u := by
  have p := (hc 1 (by omega)).2
  have q := iter_gap hl hh (i:=2) n (by omega)
  have r := (hc (2*n+2) (by omega)).1
  have s := (hc (2*n+3) (by omega)).2
  change c 1 ≤ b 2 + u at p
  change b (2*n+2) + u ≤ c (2*n+3) at r
  change c (2*n+3) ≤ b (2*n+4) + u at s
  rw [show 2+2*n=2*n+2 by omega] at q
  omega
variable {Ω ι : Type} {M : ℕ}
def score (w : ι → ℝ) (L : Ω → ι → Option (Fin M)) (x : Ω) (S : Finset ι) :=
  ∑ i ∈ S, if (L x i).isSome then w i else 0

def equalWeight (w : ι → ℝ) (L : Ω → ι → Option (Fin M))
    (x y : Ω) (S : Finset ι) :=
  ∑ i ∈ S, if (L x i).isSome ∧ L x i = L y i then w i else 0

theorem packing (S : Finset ι) (E : Finset Ω) (w : ι → ℝ)
    (L : Ω → ι → Option (Fin M)) (B : ℝ)
    (hscore : ∀ x ∈ E, B < score w L x S)
    (hbound : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → equalWeight w L x y S ≤ B) :
    E.card ≤ (M+1)^S.card := by
  let tag (x : Ω) (i : ↥S) := L x i
  have hi : Set.InjOn tag (↑E : Set Ω) := by
    intro x hx y hy h
    by_contra hne
    have he : equalWeight w L x y S = score w L x S := by
      apply sum_congr rfl
      intro i hi
      have hg : L x i = L y i := congrFun h ⟨i,hi⟩
      simp [hg]
    exact (hscore x hx).not_ge (he ▸ hbound x hx y hy hne)
  have hc := card_le_card_of_injOn tag (t:=univ) (by simp) hi
  simpa [Fintype.card_fun] using hc
def bounded (B : ℕ) (x : ℚ) : Prop := x.num.natAbs ≤ B ∧ x.den ≤ B
def cross (x y : ℚ) : ℤ := x.num * y.den - y.num * x.den

theorem cross_small {x y : ℚ} {B : ℕ} (hx : bounded B x) (hy : bounded B y) :
    (cross x y).natAbs ≤ 2 * B * B := by
  unfold cross
  apply le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  rw [two_mul, add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hy.1 hx.2)

lemma cross_zero {x y : ℚ} (h : cross x y = 0) : x = y := by
  have h' := sub_eq_zero.mp h
  have a := (Rat.divInt_eq_divInt_iff
    (Int.natCast_ne_zero.mpr x.den_pos.ne')
    (Int.natCast_ne_zero.mpr y.den_pos.ne')).mpr h'
  simpa only [Rat.num_divInt_den] using a

theorem forced {x y : ℚ} {B : ℕ} {D : ℤ} (hx : bounded B x) (hy : bounded B y)
    (hd : D ∣ cross x y) (hD : 2*B*B < D.natAbs) : x = y :=
  cross_zero (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (lt_of_le_of_lt (cross_small hx hy) hD))
def known (S : Finset ι) (L : ℚ → ι → Option (Fin M)) (x : ℚ) : Finset ι :=
  S.filter fun i => (L x i).isSome

theorem rat_list_bound (S : Finset ι) (E : Finset ℚ)
    (D : ι → ℕ) (L : ℚ → ι → Option (Fin M)) (B : ℕ)
    (hcop : (↑S : Set ι).Pairwise (Function.onFun IsCoprime (fun i => (D i : ℤ))))
    (hB : ∀ x ∈ E, bounded B x)
    (hsize : ∀ x ∈ E, 2*B*B < ∏ i ∈ known S L x, D i)
    (hmod : ∀ x ∈ E, ∀ y ∈ E, ∀ i ∈ known S L x, L x i = L y i → (D i : ℤ) ∣ cross x y) :
    E.card ≤ (M+1)^S.card := by
  let tag (x : ℚ) (i : ↥S) := L x i
  have hi : Set.InjOn tag (↑E : Set ℚ) := by
    intro x hx y hy h
    have hs : ↑(known S L x) ⊆ (↑S : Set ι) := by
      intro i hi
      exact (mem_filter.mp hi).1
    have hd : (∏ i ∈ known S L x, (D i : ℤ)) ∣ cross x y := by
      apply prod_dvd_of_coprime (hcop.mono hs)
      intro i hi
      exact hmod x hx y hy i hi (congrFun h ⟨i, hs hi⟩)
    apply forced (hB x hx) (hB y hy) hd
    rw [← Nat.cast_prod, Int.natAbs_natCast]
    exact hsize x hx
  have hc := card_le_card_of_injOn tag (t:=univ) (by simp) hi
  simpa [Fintype.card_fun] using hc
def missing (w : ι → ℝ) (L : Ω → ι → Option (Fin M)) (x : Ω) (S : Finset ι) :=
  ∑ i ∈ S, if (L x i).isSome then 0 else w i

lemma score_add_missing (w : ι → ℝ) (L : Ω → ι → Option (Fin M)) (x : Ω) (S : Finset ι) :
    score w L x S + missing w L x S = ∑ i ∈ S, w i := by
  unfold score missing
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split <;> simp

lemma missing_mono {S T : Finset ι} (w : ι → ℝ) (L : Ω → ι → Option (Fin M)) (x : Ω)
    (hw : ∀ i ∈ T, 0 ≤ w i) (h : S ⊆ T) :
    missing w L x S ≤ missing w L x T := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro i hi _
  split
  · exact le_rfl
  · exact hw i hi

lemma equalWeight_mono {S T : Finset ι} (w : ι → ℝ) (L : Ω → ι → Option (Fin M))
    (x y : Ω) (hw : ∀ i ∈ T, 0 ≤ w i) (h : S ⊆ T) :
    equalWeight w L x y S ≤ equalWeight w L x y T := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro i hi _
  split
  · exact hw i hi
  · exact le_rfl

theorem diffuse {S T : Finset ι} (E : Finset Ω) (w : ι → ℝ)
    (L : Ω → ι → Option (Fin M)) (B ε : ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (h : S ⊆ T)
    (hmiss : ∀ x ∈ E, missing w L x T ≤ ε)
    (hbound : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → equalWeight w L x y T ≤ B)
    (hsize : (M+1)^S.card < E.card) : ∑ i ∈ S, w i ≤ B + ε := by
  by_contra! hp
  apply hsize.not_ge
  refine packing S E w L B ?_ ?_
  · intro x hx
    have hm := (missing_mono w L x hw h).trans (hmiss x hx)
    have he := score_add_missing w L x S
    linarith
  · intro x hx y hy hn
    exact (equalWeight_mono w L x y hw h).trans (hbound x hx y hy hn)
end
end MultiplierLists
