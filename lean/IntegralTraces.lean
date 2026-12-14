import SmallBasis

/- Integer coordinates from the trace form on the generated subspace. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace IntegralTraces
noncomputable section
open Classical Finset NumberField IsDedekindDomain ResidueSupport LocalSumProduct
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {E : Finset F} {x y : F}
variable {d n M : ℕ} {C θ W : ℝ} {v : Place F} {S U : Finset (Place F)}
variable {r : Place F → ℕ} {R : Place F → Finset F}
open IntegerDivisors SmallBasis
variable {ι : Type} [Fintype ι] {b : ι → F} {H Q : ℝ}

def tr (x : F) : ℤ := if h : IsIntegral ℤ x then
    (IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) h)).choose else 0

def gram (b : ι → F) : Matrix ι ι ℤ := Matrix.of fun i j => tr (b i*b j)
def column (b : ι → F) (x : F) (i : ι) : ℤ := tr (b i*x)
def combo (b : ι → F) (c : ι → ℚ) := ∑ j, c j • b j

lemma tr_cast (h : IsIntegral ℤ x) : (tr x:ℚ) = Algebra.trace ℚ F x := by
  rw [tr,dite_eq_left h]
  exact (IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (L := ℚ) h)).choose_spec

lemma tr_size (hx : Small x H) (hd : Module.finrank ℚ F ≤ d) :
    |(tr x:ℝ)| ≤ d * Real.exp H := by
  have he : (tr x:ℂ) = ∑ e : F →ₐ[ℚ] ℂ, e x := by
    rw [← trace_eq_sum_embeddings,← tr_cast hx.1,map_intCast]
  have h : ‖(tr x:ℂ)‖ ≤ d * Real.exp H := by
    rw [he]
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum (g := fun _ => Real.exp H)
      (fun e _ => hx.2 e.toRingHom)).trans
    rw [sum_const,nsmul_eq_mul,card_univ,AlgHom.card]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Real.exp_pos _).le
  simpa using h

lemma combo_mem (b : ι → F) (c : ι → ℚ) : combo b c ∈ spanOf b :=
  (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨c,rfl⟩

lemma combo_lin (b : ι → F) (x : F) (c : ι → ℚ) :
    Algebra.trace ℚ F (x * combo b c) =
    ∑ j, Algebra.trace ℚ F (x*b j) * c j := by
  simp only [combo,mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma gram_apply (h : Frame b E H) (c : ι → ℚ) (i : ι) :
    ((gram b).map (Int.cast : ℤ → ℚ) |>.mulVec c) i =
      Algebra.trace ℚ F (b i * combo b c) := by
  rw [combo_lin,Matrix.mulVec,dotProduct]
  apply sum_congr rfl
  intro j _
  exact congrArg (fun z => z*c j) (tr_cast ((h.integral i).mul (h.integral j)))

lemma combo_inj (h : LinearIndependent ℚ b) : Function.Injective (combo b) := by
  intro c e he
  have hx : combo b (c-e) = 0 := by
    simp only [combo,Pi.sub_apply,sub_smul,sum_sub_distrib]
    exact sub_eq_zero.mpr he
  exact sub_eq_zero.mp (funext (Fintype.linearIndependent_iff.mp h _ hx))

lemma gram_inj (h : Frame b E H) :
    Function.Injective ((gram b).map (Int.cast : ℤ → ℚ)).mulVec := by
  intro c z he
  apply combo_inj h.independent
  apply sub_eq_zero.mp
  apply h.separate ((spanOf b).sub_mem (combo_mem _ _) (combo_mem _ _))
  intro i
  rw [mul_sub,map_sub,← gram_apply h,← gram_apply h,he,sub_self]

lemma gram_nonzero [DecidableEq ι] (h : Frame b E H) : (gram b).det ≠ 0 := by
  have hp := (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (gram_inj h))
  have hq : (Int.castRingHom ℚ) (gram b).det ≠ 0 := by
    rw [RingHom.map_det]
    exact hp.ne_zero
  exact fun he => hq (by rw [he,map_zero])

lemma reconstruction [DecidableEq ι] (h : Frame b E H)
    (hx : x ∈ spanOf b) (hi : IsIntegral ℤ x) :
    let a := (gram b).cramer (column b x)
    ∑ j, (a j:F)*b j = ((gram b).det:F)*x := by
  let G := gram b
  let a := G.cramer (column b x)
  let c := fun j => (a j:ℚ)
  have he : combo b c = (G.det:ℚ) • x := by
    apply sub_eq_zero.mp
    apply h.separate ((spanOf b).sub_mem (combo_mem _ _) ((spanOf b).smul_mem _ hx))
    intro i
    rw [mul_sub,map_sub,← gram_apply h,mul_smul_comm,map_smul,smul_eq_mul,
      ← tr_cast ((h.integral i).mul hi)]
    have hx' : (∑ j, G i j * a j) = G.det * tr (b i*x) :=
      congrFun (Matrix.mulVec_cramer G (column b x)) i
    have hu := congrArg (fun z : ℤ => (z:ℚ)) hx'
    simp only [Int.cast_sum,Int.cast_mul] at hu
    exact sub_eq_zero.mpr hu
  simpa only [combo,c,Algebra.smul_def,map_intCast] using he

lemma unit_abs (u : ℤˣ) : |((u:ℤ):ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with h|h <;> simp [h]

lemma det_bound [DecidableEq ι] (hι : Fintype.card ι ≤ d)
    (hH : 0 ≤ H) (G : Matrix ι ι ℤ)
    (h : ∀ i j, |(G i j:ℝ)| ≤ d * Real.exp H) :
    |(G.det:ℝ)| ≤ Real.exp (d*(2*d+H)) := by
  let r := Fintype.card ι
  have hd : (d:ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d:ℝ)]
  have hr : (r:ℝ) ≤ d := Nat.cast_le.mpr hι
  have hf : (r.factorial:ℝ) ≤ Real.exp ((r:ℝ)*d) := by
    rw [Real.exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (Nat.cast_nonneg r) (hr.trans hd) r)
    exact_mod_cast Nat.factorial_le_pow r
  have hg : ∀ σ : Equiv.Perm ι, |∏ i, (G (σ i) i:ℝ)| ≤
      Real.exp ((r:ℝ)*(d+H)) := by
    intro σ
    rw [Finset.abs_prod,Real.exp_nat_mul,Real.exp_add]
    apply le_trans _ (show (∏ _i : ι, Real.exp d * Real.exp H) =
      (Real.exp d * Real.exp H) ^ r from by rw [prod_const,card_univ]).le
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _)
      (fun i _ => (h (σ i) i).trans (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le))
  rw [Matrix.det_apply',Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans (sum_le_sum (g := fun _ => Real.exp ((r:ℝ)*(d+H))) ?_)
  · rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by
      linarith only [mul_le_mul_of_nonneg_right hr
        (show (0:ℝ) ≤ 2*d+H by positivity)])
  intro σ _
  simpa only [Int.cast_mul,Int.cast_prod,Int.cast_id,abs_mul,unit_abs,one_mul] using hg σ

lemma cramer_bounds [DecidableEq ι] (h : Frame b E H) (hX : Small x H)
    (hH : 0 ≤ H) (hd : Module.finrank ℚ F ≤ d) :
    |((gram b).det:ℝ)| ≤ Real.exp (d*(2*d+(H+H))) ∧
    ∀ j, |((gram b).cramer (column b x) j:ℝ)| ≤ Real.exp (d*(2*d+(H+H))) := by
  have hb : ∀ i, Small (b i) H := fun i => ⟨h.integral i,h.arch i⟩
  have hg : ∀ i j, |(gram b i j:ℝ)| ≤ d * Real.exp (H+H) :=
    fun i j => tr_size ((hb i).mul (hb j)) hd
  have hi := h.independent.fintype_card_le_finrank.trans hd
  refine ⟨det_bound hi (by positivity) _ hg,?_⟩
  intro j
  rw [Matrix.cramer_apply]
  apply det_bound hi (by positivity)
  intro i k
  rw [Matrix.updateCol_apply]
  split
  · exact tr_size ((hb i).mul hX) hd
  · exact hg i k

end
end IntegralTraces
