import ResidueSupport

/- Integral denominators and the size of a common integer modulus at a finite set of places. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace IntegerDivisors
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}

def bundle (S : Finset (Place F)) (r : Place F → ℕ) : Ideal (𝓞 F) :=
  ∏ v ∈ S, v.asIdeal ^ r v

def divisor (S : Finset (Place F)) (r : Place F → ℕ) := Ideal.absNorm (bundle S r)

lemma divisor_prod (S : Finset (Place F)) (r : Place F → ℕ) :
    divisor S r = ∏ v ∈ S, Ideal.absNorm v.asIdeal ^ r v := by
  simp only [divisor,bundle,map_prod,map_pow]

lemma size_pos (v : Place F) : 0 < Ideal.absNorm v.asIdeal :=
  lt_trans Nat.zero_lt_one (NumberField.HeightOneSpectrum.one_lt_absNorm v)

lemma divisor_pos (S : Finset (Place F)) (r : Place F → ℕ) : 0 < divisor S r := by
  rw [divisor_prod]
  exact prod_pos fun v _ => pow_pos (size_pos v) _

lemma log_divisor (S : Finset (Place F)) (r : Place F → ℕ) :
    Real.log (divisor S r) = wt S r := by
  rw [divisor_prod,Nat.cast_prod,Real.log_prod]
  · apply sum_congr rfl
    intro v _
    rw [Nat.cast_pow,Real.log_pow,mul_comm]
    rfl
  intro v _
  exact Nat.cast_ne_zero.mpr (pow_pos (size_pos v) _).ne'

lemma wt_nonneg (S : Finset (Place F)) (r : Place F → ℕ) : 0 ≤ wt S r :=
  sum_nonneg (WeightedPlaces.weight_nonneg (fun v _ => (logSize_pos v).le) r)

lemma wt_scale (S : Finset (Place F)) (r : Place F → ℕ) (m : ℕ) :
    wt S (fun v => m*r v) = m * wt S r := by
  unfold wt WeightedPlaces.total WeightedPlaces.weight
  rw [mul_sum]
  exact sum_congr rfl (fun v _ => by push_cast;ring)

lemma divisor_mem (v : Place F) (hv : v ∈ S) (r : Place F → ℕ) :
    (divisor S r : 𝓞 F) ∈ v.asIdeal ^ r v := by
  have h : v.asIdeal ^ r v ∣ bundle S r := dvd_prod_of_mem _ hv
  exact Ideal.le_of_dvd h (Ideal.absNorm_mem _)

lemma divisor_bound (v : Place F) (hv : v ∈ S) (r : Place F → ℕ) :
    valAt v (divisor S r : F) ≤ WithZero.exp (-(r v:ℤ)) := by
  have h := (v.intValuation_le_pow_iff_mem (divisor S r : 𝓞 F) (r v)).mpr
    (divisor_mem v hv r)
  rw [← v.valuation_of_algebraMap (K := F)] at h
  simpa [valAt] using h

lemma nat_le_one (v : Place F) (m : ℕ) : valAt v (m:F) ≤ 1 := by
  simpa [valAt] using v.valuation_le_one (K := F) (m : 𝓞 F)

lemma int_le_one (v : Place F) (m : ℤ) : valAt v (m:F) ≤ 1 := by
  simpa [valAt] using v.valuation_le_one (K := F) (m : 𝓞 F)

lemma integral_of_local (x : F) (h : ∀ v : Place F, valAt v x ≤ 1) :
    IsIntegral ℤ x := by
  obtain ⟨a,rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F x h
  exact a.property

lemma common_bound {m : ℕ} (hm : 0 < m) (hd : Module.finrank ℚ F ≤ d)
    (h : ∀ v ∈ S, valAt v (m:F) ≤ WithZero.exp (-(r v:ℤ))) :
    wt S r ≤ d * Real.log m := by
  have hmem : (m : 𝓞 F) ∈ bundle S r := by
    unfold bundle
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
    · apply Ideal.mem_iInf.mpr
      intro v
      apply Ideal.mem_iInf.mpr
      intro hv
      apply (v.intValuation_le_pow_iff_mem _ _).mp
      rw [← v.valuation_of_algebraMap (K := F)]
      simpa [valAt] using h v hv
    · exact fun v _ w _ hn => (v.isCoprime_of_ne w hn).pow
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at hdiv
  have hle : divisor S r ≤ m^d :=
    (Nat.le_of_dvd (pow_pos hm _) hdiv).trans (Nat.pow_le_pow_right hm hd)
  have hp := Real.log_le_log (Nat.cast_pos.mpr (divisor_pos S r) :
    (0:ℝ) < divisor S r) (Nat.cast_le.mpr hle)
  rwa [log_divisor,Nat.cast_pow,Real.log_pow] at hp

lemma times_small {a : F} {k : ℤ}
    (ha : valAt v a ≤ WithZero.exp (-k)) (hx : x ≠ 0)
    (hk : -placeOrd v x ≤ k) : valAt v (a*x) ≤ 1 := by
  rw [map_mul]
  apply (mul_le_mul_of_nonneg_right ha zero_le).trans
  rw [← exp_ord _ _ hx,← WithZero.exp_add,← WithZero.exp_zero,
    WithZero.exp_le_exp]
  change -k + -placeOrd v x ≤ 0
  omega

lemma remove_denominator (hx : x ≠ 0) (hs : ∀ v ∉ S, placeOrd v x = 0) :
    ∃ m : ℕ, 0 < m ∧ Real.log m = cost S x ∧ IsIntegral ℤ ((m:F)*x) := by
  let r := fun v => (placeOrd v x).natAbs
  refine ⟨divisor S r,divisor_pos _ _,log_divisor _ _,integral_of_local _ ?_⟩
  intro v
  by_cases hv : v ∈ S
  · apply times_small (divisor_bound v hv r) hx
    unfold r
    omega
  · apply times_small (k := 0) _ hx (by rw [hs v hv,neg_zero])
    rw [neg_zero,WithZero.exp_zero]
    exact nat_le_one v _

lemma one_le_weight (h : 0 < wt S r) : Real.log 2 ≤ wt S r := by
  rw [← log_divisor] at h ⊢
  have hp := (Real.log_pos_iff (Nat.cast_nonneg _)).mp h
  have hn : 2 ≤ divisor S r := by
    have : 1 < divisor S r := by exact_mod_cast hp
    omega
  exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)

lemma denominator (h : Lists E d n M C θ S U r R) (hx : x ∈ E) :
    ∃ m : ℕ, 0 < m ∧ Real.log m ≤ C*wt S r ∧ IsIntegral ℤ ((m:F)*x) := by
  obtain ⟨m,hm,he,hi⟩ := remove_denominator (fun hx' => h.nz (hx' ▸ hx)) (h.units x hx)
  exact ⟨m,hm,he.le.trans (h.height x hx),hi⟩

end
end IntegerDivisors
