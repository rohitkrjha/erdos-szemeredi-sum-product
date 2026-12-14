import ResidueSupport

/- Uniform short-list sparsity implies both mixed growth and the iterated conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace ListsToMixed
noncomputable section
open Classical Finset FiniteInformation TailWeights

variable {Ω A B C : Type} {s : Finset Ω} {p : Ω → A} {i j : Ω}
open ResidueSupport LocalRefinement RetainedEntropy SeparateHistories ProductPosterior
open ErdosSzemeredi.Corollaries.SumProduct.ExplicitConstantsForm
open scoped Pointwise
variable {D τ θ α β ρ δ : ℝ} {d n M B₀ : ℕ}

/-- One precision factor, fixed before the list size. The number field, primes
and sizes of the orders are all allowed to vary after the cardinality bound. -/
def Short : Prop :=
  ∀ d : ℕ, 0 < d → ∀ C θ : ℝ, 0 < C → 0 < θ → θ ≤ 1 →
    ∃ n : ℕ, 0 < n ∧ ∀ M : ℕ, ∃ B : ℕ,
      ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ E : Finset F, HasLists E d n M C θ → E.card ≤ B

lemma choose_budget (hd : 0 < d) (hD : 1 ≤ D) (hτ : 0 < τ) (hδ : 0 < δ) :
    ∃ θ α β ρ, Budget D τ θ α β ρ d ∧ 0 < ρ ∧ d*ρ ≤ δ/16 := by
  have hD' : 0 < D := by linarith
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  let θ := τ/2
  let α := (τ/8)/D
  let β := (32*d:ℝ)/θ
  let ρ := min ((δ/16)/d) ((τ/8)/(β+2))
  have a : 0 < α := by unfold α; positivity
  have t : 0 < θ := by unfold θ; positivity
  have b : 0 < β := by unfold β; positivity
  have r : 0 < ρ := by unfold ρ; positivity
  refine ⟨θ,α,β,ρ,⟨t,by unfold θ; linarith,a,b,?_,?_⟩,r,?_⟩
  · unfold β
    rw [mul_div_cancel₀ _ t.ne']
  · have hr : ρ * (β+2) ≤ τ/8 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have ha : α*D = τ/8 := div_mul_cancel₀ _ hD'.ne'
    unfold θ
    linarith
  · rw [mul_comm]
    exact (le_div_iff₀ hd').mp (min_le_left _ _)

lemma threshold (e H : ℝ) (he : 0 < e) (B : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 1 < N ∧ H ≤ Real.log N ∧
      ∀ j : ℕ, j ≤ B → Real.log (2*(j:ℝ)) < e * Real.log N := by
  let a := max H (Real.log (2*((B:ℝ)+1))/e)
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp a)
  refine ⟨n+2,?_⟩
  intro N hN
  have hn' : Real.exp a < (N:ℝ) := hn.trans_le (Nat.cast_le.mpr (by omega))
  have hp : (0:ℝ) < N := (Real.exp_pos a).trans hn'
  have h := (Real.lt_log_iff_exp_lt hp).mpr hn'
  obtain ⟨h1,h2⟩ := max_lt_iff.mp h
  refine ⟨by omega,h1.le,?_⟩
  intro j hj
  rw [mul_comm e _]
  apply lt_of_le_of_lt _ ((div_lt_iff₀ he).mp h2)
  by_cases h0 : j = 0
  · rw [h0,Nat.cast_zero,mul_zero,Real.log_zero]
    exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) B])
  · exact Real.log_le_log (by positivity) (by
      linarith [show (j:ℝ) ≤ B by exact_mod_cast hj])

/-- The constants are uniform in the field as well as in the input sets. -/
theorem for_exponent (hs : Short) (d : ℕ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ N₀ : ℕ, ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F ≤ d →
      ∀ (S T U : Finset F) (N : ℕ), S.Nonempty → T.Nonempty → U.Nonempty →
      (0:F) ∉ S → (0:F) ∉ U → S.card ≤ N → T.card ≤ N → U.card ≤ N → N₀ ≤ N →
      (S.card*T.card:ℝ) * (N:ℝ)^(-δ) < (S+T).card ∨
        (S.card*U.card:ℝ) * (N:ℝ)^(-δ) < (S*U).card := by
  let e := allowance δ
  have he := allowance_pos hδ
  let param := constants he
  have hd : 0 < d+1 := Nat.succ_pos _
  obtain ⟨θ,α,β,ρ,a,hr,hloss⟩ := choose_budget hd (bound_ge_one param)
    (tolerance_range param).1 hδ
  have ht := a.theta_le.trans (show tolerance param ≤ 1 from by
    linarith [(tolerance_range param).2])
  have ha := a.a
  obtain ⟨n,hn,hM⟩ := hs (d+1) hd (2/α) θ (by positivity) a.theta ht
  obtain ⟨c,K,H,hK⟩ := choose_setup hδ hr hloss (2*n+4)
  obtain ⟨B,hB⟩ := hM (finiteCap K n)
  obtain ⟨N₀,hN⟩ := threshold e H he B
  refine ⟨N₀,?_⟩
  intro F _ _ deg S T U N s t u nS nU sS sT sU h
  obtain ⟨hn',hL,hj⟩ := hN N h
  have hdim : Module.finrank ℚ F ≤ d+1 := Nat.le_succ_of_le deg
  have hem : Fintype.card (F →+* ℂ) ≤ d+1 := by
    rw [NumberField.Embeddings.card]
    exact hdim
  by_contra! hsmall
  obtain ⟨A,p,hp⟩ := from_failure (hK _ hL) param (fun σ : F →+* ℂ => σ) hem
    hδ hδ' hn' s t u nS nU sS sT sU hsmall.1 hsmall.2
  obtain ⟨E,hsize,he'⟩ := extract_lists hp hn a
  exact (hj _ (hB F hdim E he')).not_ge hsize

theorem asymptotic_mixed (h : Short) : ∃ N₀, SumProductWith N₀ := by
  have hδ : ∀ n : ℕ, 0 < (1 / ((n:ℝ)+1)) ∧ (1 / ((n:ℝ)+1)) ≤ 1 := by
    intro n
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  choose N hN using fun (d n : ℕ) => for_exponent h d (hδ n).1 (hδ n).2
  exact ⟨N,hN⟩

theorem asymptotic_both (h : Short) :
    ∃ N₀, SumProductWith N₀ ∧ ManyFoldWith (MixedIterations.transfer N₀) := by
  obtain ⟨N₀,hN⟩ := asymptotic_mixed h
  exact ⟨N₀,hN,MixedIterations.many_of_mixed hN⟩

end
end ListsToMixed
