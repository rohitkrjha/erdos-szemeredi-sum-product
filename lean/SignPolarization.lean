import RepeatedRows

/- Sign polarization, with explicit order parameters. For the
application we pass to the algebraic closure to obtain Frobenius
roots and send the resulting certificate back to the prime field. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace SignPolarization
noncomputable section
open Classical Finset SignSwitch LevelRetractions ProbeConversion
  DecodingMatrices ChartTests ChartChannels TaylorProbes JetBounds
  MvPolynomial SignedWeights PivotEnergy WittEvaluation IntegralExpressions
open WittChart (Dim)

variable {I J K F U W X L : Type} [Fintype I] [Fintype J] [Field K] [Field F]
  {p s t q D N c : ℕ} [Fact p.Prime] {A : I → J → ℤ}

def reciprocal (K : Type) [Field K] (A : I → J → ℤ) :=
  fun i j => (A i j : K) / Fintype.card I

omit [Fintype J] [Fact p.Prime] in
lemma split [Nonempty I] [CharP K p] (h : Design A) (hp : Fintype.card I < p) :
    Dilation.Split (reduce K A) (reciprocal K A) := by
  have hn : (Fintype.card I:K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact fun hh => hp.not_ge (Nat.le_of_dvd Fintype.card_pos hh)
  intro j k
  have hg := congrArg (fun a : ℤ => (a:K)) (gram h j k)
  simp only [Int.cast_sum,Int.cast_mul,apply_ite Int.cast,Int.cast_natCast,Int.cast_zero] at hg
  simp only [reduce,reciprocal,← mul_div_assoc,← sum_div,hg]
  split
  · exact div_self hn
  exact zero_div _

omit [Fintype J] in
lemma fix [CharP K p] (A : I → J → ℤ) (k : ℕ) :
    Dilation.Fixed (reciprocal K A) (p^k) := by
  intro i j
  unfold reciprocal
  rw [← iterateFrobenius_def,map_div₀,map_intCast,map_natCast]

lemma systems [Nonempty I] [CharP K p] (h : Design A)
    (hq : 2 ≤ q) (ht : 200 * (c*t) ≤ Fintype.card I * q)
    (hp : Fintype.card I < p) (hr : RepeatedRows.hurdle A q (c*t) < p) :
    Systems A K s p q (c*(t*p^s)) := by
  obtain ⟨R⟩ := RepeatedRows.line (K:=K) h hq ht hr
  apply sufficient (split h hp) (fix A) R
  rw [← mul_assoc,Nat.mul_div_cancel _ (pow_pos (Fact.out : Nat.Prime p).pos _)]

variable [Fintype U]

omit [Fintype J] in
lemma high_extend [Algebra K F] {f : Scalar J s K} {x : J → ℤ} {b : ℤ}
    (h : High (pointZ p s K x) b f) :
    High (pointZ p s F x) b (MvPolynomial.map (algebraMap K F) f) := by
  have he : shift (pointZ p s F x) (MvPolynomial.map (algebraMap K F) f) =
      MvPolynomial.map (algebraMap K F) (shift (pointZ p s K x) f) := by
    clear h
    induction f using MvPolynomial.induction_on with
    | C a => rw [map_C,shift_C,shift_C,map_C]
    | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
    | mul_X f j ih =>
      rw [map_mul,map_X,map_mul,ih,map_mul,map_mul,PrimeProjection.shift_base]
  rw [High,he]
  exact Bound.transfer h _

omit [Fintype J] in
lemma cast_response [Algebra K F] (w : U → Scalar J s K) (M : Matrix U W ℤ) (a : W) :
    MvPolynomial.map (algebraMap K F) (response w M a) =
      response (fun u => MvPolynomial.map (algebraMap K F) (w u)) M a := by
  simp [response,map_sum,map_mul,map_intCast]

omit [Fintype J] in
lemma ascend (F : Type) [Field F] [Algebra K F]
    {x : X → J → ℤ} {M : X → L → Matrix U W ℤ}
    (h : Certified x M s N D p K) : Certified x M s N D p F := by
  intro t a
  obtain ⟨w,hw,hz,hr⟩ := h t a
  refine ⟨fun u => MvPolynomial.map (algebraMap K F) (w u),fun u =>
    Bound.transfer (hw u) _,?_,?_⟩
  · intro i l k b
    simpa only [map_sub,cast_response] using high_extend (F:=F) (hz i l k b)
  intro l b
  simpa only [map_sub,cast_response,apply_ite (MvPolynomial.map (algebraMap K F)),
    map_one,map_zero] using high_extend (F:=F) (hr l b)

variable {ι : Type} [Fintype ι] [DecidableEq W]

omit [Fintype I] [Fintype J] in
lemma descend [CharP K p] {x : X → I → ℤ} {M : X → L → Matrix U W ℤ}
    (h : CertifiedAt ι p q N K x M) :
    CertifiedAt ι p q N (ZMod p) x M := by
  let _ := ZMod.algebra K p
  have hi : Function.Injective (Algebra.linearMap (ZMod p) K) :=
    (algebraMap (ZMod p) K).injective
  obtain ⟨u,hu⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  have ho : u 1 = 1 := by simpa using LinearMap.congr_fun hu 1
  have hone : PrimeProjection.pull u (1 : Scalars I ι K) = 1 := by
    simpa only [map_one,ho] using
      PrimeProjection.pull_C (α:=SlotCounts.Slot I (Dim ι)) u 1
  intro t a
  obtain ⟨w,hw,hz,hr⟩ := h t a
  refine ⟨fun i => PrimeProjection.pull u (w i),fun i j =>
    PrimeProjection.weight u (hw i j),?_,?_⟩
  · intro i l k b
    simpa only [map_sub,PrimeProjection.pull_response] using
      PrimeProjection.pull_high u (hz i l k b)
  intro l b
  simpa only [map_sub,PrimeProjection.pull_response,apply_ite (PrimeProjection.pull u),
    hone,map_zero] using PrimeProjection.pull_high u (hr l b)

theorem polarize [Nonempty I] [Infinite K] [CharP K p] (ι : Type) [Fintype ι]
    (h : Design A) (hq : 2 ≤ q) (ht : 200 * (c*t) ≤ Fintype.card I * q)
    (hp : Fintype.card I < p) (hr : RepeatedRows.hurdle A q (c*t) < p)
    (hD : c*t < p) {x : X → J → ℤ} {M : X → L → Matrix U W ℤ}
    (hw : Certified x M (Dim ι) (t*p^Dim ι) (c*(t*p^Dim ι)) p K) :
    CertifiedAt ι p ((Dim ι+1)*q) (t*p^Dim ι) (ZMod p) (code A ∘ x) M := by
  have hd : c*(t*p^Dim ι) < p^(Dim ι+1) := by
    rw [← mul_assoc,pow_succ']
    exact Nat.mul_lt_mul_of_pos_right hD (pow_pos (Fact.out : Nat.Prime p).pos _)
  exact descend (convert_certificate ι hd (systems h hq ht hp hr)
    (ascend (AlgebraicClosure K) hw))

end
end SignPolarization
