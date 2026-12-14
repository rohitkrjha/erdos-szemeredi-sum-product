import WittEquivariance

/- Polarization of the integer-probe certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 1480000
namespace ProbeConversion
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual WittEvaluation JetBounds WittEncoding
  GradedRetraction EncodedTests PairLayers WittEquivariance IntegralExpressions
  ChartTests ChartChannels DecodingMatrices TaylorProbes BlockPolynomials
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K U W L X ι : Type} [Fintype ι] [Fintype I] [Fintype J]
  [Field K] [Infinite K] {p s q N D : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {E : Slot J s → Scalar I s K} {A : I → J → ℤ}

def cap (p q : ℕ) (x : Slot I s) := q * p^(s-x.2.val)

def axis (i : I) : I → ℤ := fun j => if j = i then 1 else 0

omit [Fact p.Prime] in
lemma spent {x : Expn I s} (h : ∀ j, x j < cap p q j) (i : I) :
    weight (DistributionDegrees.score p (axis i)) x ≤ (↑((s+1)*q*p^s):ℤ) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type,
    sum_eq_single_of_mem i (mem_univ _)]
  · have hm (j : Fin (s+1)) :
        x (i,j) • DistributionDegrees.score p (axis i) (i,j) ≤ (↑(q*p^s):ℤ) := by
      have ht := Nat.mul_le_mul_right (p^j.val) (h (i,j)).le
      simp only [cap,mul_assoc,← pow_add,Nat.sub_add_cancel (show j.val ≤ s from
        Nat.le_of_lt_succ j.isLt)] at ht
      simp only [DistributionDegrees.score,WittGrading.place,axis,ite_true,zero_mul,
        add_zero,one_mul,nsmul_eq_mul]
      exact_mod_cast ht
    refine (sum_le_sum (s:=univ) (fun j _ => hm j)).trans ?_
    simp [mul_assoc]
  intro j _ hj
  simp [DistributionDegrees.score,axis,hj,WittGrading.place]

omit [Fintype J] in
lemma channel (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D (cap p q))
    (f : Scalar J s K) (i : I) :
    Bound (DistributionDegrees.score p (axis i)) (↑((s+1)*q*p^s)) (transpose hd R f) := by
  intro x hx
  obtain ⟨y,hy,hn⟩ := DualSupport.right hd (small hd R f) hx (axis i)
  rw [← hy]
  have hb : weight (wt p) y ≤ D :=
    le_of_not_gt (fun he => hn (too_heavy (small hd R f) he))
  rw [by_pairs hd R (basis_mem K hb)] at hn
  exact spent (lost R (by intro he; exact hn (by rw [he,map_zero]; rfl))) i

omit [Fintype J] in
lemma all_channels (hd : D < p^(WittChart.Dim ι+1))
    {E : Slot J (WittChart.Dim ι) → Scalars I ι K}
    (R : Retract (wt p) (wt p) E D (cap p q))
    (f : Scalars J ι K) :
    Per p ((WittChart.Dim ι+1)*q) (transpose hd R f) := by
  intro i
  have he : localWeight i (cost ι p) =
      (DistributionDegrees.score p (axis i) : Slot I (WittChart.Dim ι) → ℤ) := by
    funext a
    by_cases h : a.1 = i <;>
      simp [localWeight,cost,DistributionDegrees.score,WittGrading.place,axis,h]
  rw [he]
  exact channel hd R f i

def code (A : I → J → ℤ) (x : J → ℤ) (i : I) := ∑ j, A i j * x j

omit [Fintype I] in
lemma point (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] (A : I → J → ℤ) (x : J → ℤ) :
    pointZ p s K (code A x) = encode A (pointZ p s K x) := by
  funext i
  simp [pointZ,code,encode]

variable [Fintype U]

omit [Fintype I] [Fintype J] [Infinite K] in
lemma answer (T : Scalar J s K →ₗ[K] Scalar I s K)
    (w : U → Scalar J s K) (M : Matrix U W ℤ) (a : W) :
    T (response w M a) = response (T ∘ w) M a := by
  rw [response,response,map_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_comm,mul_comm (Function.comp _ _ _),← map_intCast (C : K →+* Scalar J s K),
    ← map_intCast (C : K →+* Scalar I s K),← smul_eq_C_mul,← smul_eq_C_mul,map_smul]
  rfl

omit [Fintype J] [Infinite K] [CharP K p] [Fact p.Prime] [PerfectRing K p] in
lemma answer_degree {w : U → Scalar J s K} (hw : ∀ i, Bound (deg p) D (w i))
    (M : Matrix U W ℤ) (a : W) : Bound (deg p) D (response w M a) := by
  apply Bound.sum
  intro u _
  rw [← map_intCast (C : K →+* Scalar J s K)]
  exact ((hw u).mul (Bound.const _ _)).mono (by omega)

open WittChart (Dim)

def Systems (A : I → J → ℤ) (K : Type) [Field K] (s p q D : ℕ) :=
  ∀ E : Slot J s → Scalar I s K, (∀ i, Layer (wt p) (wt p i) (E i)) →
    (∀ i j t, (E (j,t)).coeff (Finsupp.single (i,t) 1) = (A i j : K)) →
    Nonempty (Retract (wt p) (wt p) E D (cap p q))

theorem convert_certificate [DecidableEq W] (ι : Type) [Fintype ι]
    (hd : D < p^(Dim ι+1)) (hA : Systems A K (Dim ι) p q D)
    {x : X → J → ℤ} {M : X → L → Matrix U W ℤ}
    (h : Certified x M (Dim ι) N D p K) :
    CertifiedAt ι p ((Dim ι+1)*q) N K (code A ∘ x) M := by
  obtain ⟨E,hE,hc,he⟩ := EncodedTests.symbols (K:=K) p (Dim ι) A
  obtain ⟨R⟩ := hA E hE hc
  intro t a
  obtain ⟨w,hw,hz,hr⟩ := h t a
  refine ⟨transpose hd R ∘ w,fun u => all_channels (ι:=ι) hd R (w u),?_,?_⟩
  · intro i l k b
    have hb : response w (M i l) b - response w (M i k) b ∈ through J (Dim ι) p D K :=
      (answer_degree hw (M i l) b).sub (answer_degree hw (M i k) b)
    have hu := jet_ok hd R hE he hb (hz i l k b)
    rw [map_sub,answer,answer,← point] at hu
    exact hu
  intro l b
  have hb : (response w (M t l) b - if a = b then 1 else 0) ∈
      through J (Dim ι) p D K := by
    refine Bound.sub (answer_degree hw (M t l) b) ?_
    split
    · exact (Bound.one _).mono (Nat.cast_nonneg _)
    exact Bound.zero _ _
  have hr' : High (pointZ p (Dim ι) K (x t)) ((N:ℤ)+1)
      (response w (M t l) b - if a = b then 1 else 0) := by
    by_cases ha : a = b
    · simpa only [ite_eq_left ha] using hr l b
    simpa only [ite_eq_right ha] using hr l b
  have hu := jet_ok hd R hE he hb hr'
  rw [map_sub,answer,apply_ite (transpose hd R),keep_one,map_zero,← point] at hu
  exact hu

end
end ProbeConversion
