import IntegerTests

/- The stated inequalities with arbitrary real losses and real size bounds.
Zero is allowed in either multiplicative factor if it has a nonzero member. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace RealSumProduct
noncomputable section
open Classical Finset Module ErdosSzemeredi.Corollaries.SumProduct
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm
open scoped Pointwise

variable {F : Type} [Field F] {A B C : Finset F} {N ε : ℝ} {n d m : ℕ}
variable {N₀ : ℕ → ℕ → ℕ}

def exponent (n : ℕ) := 1 / ((n:ℝ)+1)

lemma choose_loss (he : 0 < ε) : ∃ n : ℕ, 2*exponent n ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
  refine ⟨n,?_⟩
  unfold exponent
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ he).mp hn]

lemma floors (hm : (1:ℝ) ≤ m) (hn : (m:ℝ) ≤ N) (he : 2*exponent n ≤ ε)
    (hl : (4:ℝ)^(n+1) ≤ N) :
    4*N^(-ε) ≤ (m:ℝ)^(-exponent n) := by
  have h1 := hm.trans hn
  have h0 : 0 < N := zero_lt_one.trans_le h1
  have hp : 0 < exponent n := by unfold exponent; positivity
  have ht : (4:ℝ) ≤ N^(exponent n) := by
    have hh := Real.rpow_le_rpow (by positivity) hl hp.le
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)] at hh
    have ht : ((n+1:ℕ):ℝ) * exponent n = 1 := by
      unfold exponent
      push_cast
      field_simp
    rwa [ht,Real.rpow_one] at hh
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ N^(-ε))).trans ?_
  rw [← Real.rpow_add h0]
  exact (Real.rpow_le_rpow_of_exponent_le h1 (show exponent n + -ε ≤ -exponent n by linarith)).trans
    (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hm) hn (neg_nonpos.mpr hp.le))

lemma trim (h : (A.erase 0).Nonempty) : (#A:ℝ) ≤ 2*#(A.erase 0) := by
  by_cases h0 : (0:F) ∈ A
  · have hp := Finset.card_pos.mpr h
    rw [card_erase_of_mem h0] at hp ⊢
    exact_mod_cast (by omega : #A ≤ 2*(#A-1))
  rw [erase_eq_of_notMem h0]
  linarith [Nat.cast_nonneg (α := ℝ) #A]

def Mixed : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ (A B C : Finset F) (N : ℝ), (N₀:ℝ) ≤ N →
    (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C)

def Iterated : Prop :=
  ∀ (d h : ℕ), 2 ≤ h → ∀ (ε : ℝ), 0 < ε → ∃ c : ℕ, 0 < c ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ A : Finset F, A.Nonempty →
    (#A:ℝ)^((h:ℝ)-ε) ≤ (c:ℝ)*max (#(sums h A):ℝ) (#(prods h A):ℝ)

lemma adjust {a b c d x y : ℝ} (ha : a ≤ 2*b) (hc : c ≤ 2*d)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hc' : 0 ≤ c) (hx : 0 ≤ x) (h : 4*x ≤ y) :
    a*c*x ≤ b*d*y := by
  exact (mul_le_mul_of_nonneg_right (mul_le_mul ha hc hc' (by positivity)) hx).trans
    ((le_of_eq (by ring : 2*b*(2*d)*x = b*d*(4*x))).trans
      (mul_le_mul_of_nonneg_left h (by positivity)))

theorem mixed (h : SumProductWith N₀) : Mixed := by
  intro d ε he
  obtain ⟨n,hn⟩ := choose_loss he
  let k := max 2 (max (N₀ d n) (4^(n+1)))
  have hk : 2 ≤ k := le_max_left ..
  refine ⟨k,hk,?_⟩
  intro F hF hNF hd A B C N hN hA hB hC ha hb hc
  let m := ⌊N⌋₊
  have hm : k ≤ m := Nat.le_floor hN
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have h0 : (0:ℝ) ≤ N := le_trans (by positivity) hN
  have h4 : 4^(n+1) ≤ N := le_trans (by exact_mod_cast
    (show 4^(n+1) ≤ k from le_max_of_le_right (le_max_right ..))) hN
  have hv := floors h1 (Nat.floor_le h0) hn h4
  have hf := h d n F hd (A.erase 0) B (C.erase 0) m hA hB hC (notMem_erase _ _) (notMem_erase _ _)
    (card_erase_le.trans (Nat.le_floor ha)) (Nat.le_floor hb) (card_erase_le.trans (Nat.le_floor hc))
    ((le_max_of_le_right (le_max_left ..)).trans hm)
  rcases hf with hf|hf
  · left
    have hs : (#(A.erase 0+B):ℝ) ≤ #(A+B) :=
      Nat.cast_le.mpr (card_le_card (add_subset_add (erase_subset ..) (Subset.refl _)))
    have h' : (#B:ℝ) ≤ 2*#B := by linarith [Nat.cast_nonneg (α := ℝ) #B]
    exact lt_of_le_of_lt (adjust (trim hA) h' (by positivity) (by positivity) (by positivity)
      (by positivity) hv) (hf.trans_le hs)
  right
  have hs : (#(A.erase 0*C.erase 0):ℝ) ≤ #(A*C) :=
    Nat.cast_le.mpr (card_le_card (mul_subset_mul (erase_subset ..) (erase_subset ..)))
  exact lt_of_le_of_lt (adjust (trim hA) (trim hC) (by positivity) (by positivity) (by positivity)
    (by positivity) hv) (hf.trans_le hs)

theorem iterated {c : ℕ → ℕ → ℕ → ℕ} (h : ManyFoldWith c) : Iterated := by
  intro d j hj ε he
  obtain ⟨n,hn⟩ := choose_loss he
  have hp : 0 < exponent n := by unfold exponent; positivity
  refine ⟨c j d n + 1,Nat.succ_pos _,?_⟩
  intro F hF hNF hd A ha
  have h1 : (1:ℝ) ≤ #A := by exact_mod_cast (card_pos.mpr ha : 1 ≤ #A)
  have hv : (j:ℝ)-ε ≤ (j:ℝ)-exponent n := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le h1 hv).trans ((h j d n hj F hd A ha).trans ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)

def Integers : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (A B C : Finset ℤ) (N : ℝ),
    (N₀:ℝ) ≤ N → (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C)

def ClassicalBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ A : Finset ℤ, N₀ ≤ #A →
    (#A:ℝ)^(2-ε) < max (#(A+A):ℝ) (#(A*A):ℝ)

theorem integers (h : Mixed) : Integers := by
  intro ε he
  obtain ⟨n,hn,hh⟩ := h 1 ε he
  refine ⟨n,hn,?_⟩
  intro A B C N hN hA hB hC ha hb hc
  let _ : DecidableEq ℚ := fun a b => Classical.propDecidable (a = b)
  let f := Int.castRingHom ℚ
  have hi : Function.Injective f := Int.cast_injective
  have hf (X : Finset ℤ) : #(X.image f) = #X := card_image_of_injective _ hi
  have hz (X : Finset ℤ) (hx : (X.erase 0).Nonempty) : ((X.image f).erase 0).Nonempty := by
    obtain ⟨x,hx⟩ := hx
    obtain ⟨hz,hx⟩ := mem_erase.mp hx
    exact ⟨f x,mem_erase.mpr ⟨fun he => hz (hi (he.trans (map_zero f).symm)),mem_image_of_mem f hx⟩⟩
  have hv := hh ℚ (by simp) (A.image f) (B.image f) (C.image f) N hN
    (hz _ hA) (hB.image _) (hz _ hC) (by rwa [hf]) (by rwa [hf]) (by rwa [hf])
  rw [← image_add f,← image_mul f,hf,hf,hf,hf,hf] at hv
  exact hv

theorem classical_bound (h : Integers) : ClassicalBound := by
  intro ε he
  obtain ⟨n,hn,hh⟩ := h ε he
  refine ⟨n,?_⟩
  intro A ha
  have h0 : 2 ≤ #A := hn.trans ha
  have hA : (A.erase 0).Nonempty := by
    apply card_pos.mp
    by_cases h : (0:ℤ) ∈ A
    · rw [card_erase_of_mem h]
      omega
    rw [erase_eq_of_notMem h]
    omega
  have hp : 0 < (#A:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv := hh A A A #A (Nat.cast_le.mpr ha) hA (card_pos.mp (by omega)) hA le_rfl le_rfl le_rfl
  rw [sub_eq_add_neg,Real.rpow_add hp,Real.rpow_two,sq]
  exact lt_max_iff.mpr hv

end
end RealSumProduct
