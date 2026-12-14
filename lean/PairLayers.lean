import GradedRetraction

/- Transfer along a retraction of the low-weight distribution
module. Truncation at D is harmless for testing inputs through D. -/
set_option autoImplicit false
set_option maxHeartbeats 1140000
namespace PairLayers
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual WittEvaluation JetBounds WittEncoding
  GradedRetraction EncodedTests
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Field K] [Infinite K] {p s D d : ℕ} [Fact p.Prime]
  [CharP K p] {u f : Scalar I s K}

lemma mismatch (hu : Layer (wt p) d u) (hf : f ∈ through I s p D K) (hd : D < d) :
    pairing p K u f = 0 := by
  rw [raw u,map_sum,LinearMap.sum_apply]
  apply sum_eq_zero
  intro x hx
  rw [map_smul,LinearMap.smul_apply,too_heavy hf (hd.trans_eq (hu _ hx).symm),smul_zero]

omit [Infinite K] [CharP K p] [Fact p.Prime] in
lemma inside (h : Layer (wt p) d u) (hd : d ≤ D) : u ∈ through I s p D K :=
  belongs.mpr fun x hx => (h x hx).le.trans hd

lemma action_small (u : Scalar I s K) (h : f ∈ through I s p D K) :
    action p K u f ∈ through I s p D K := by
  rw [raw u,map_sum,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro x _
  rw [map_smul,LinearMap.smul_apply]
  apply Submodule.smul_mem
  have he : Bound (deg p) ((D:ℤ) - weight (deg p) x) (action p K (mon K x) f) :=
    act_degree (fun _ => 1) h x
  exact he.mono (by rw [w_deg]; omega)

variable [Fintype I] [Fintype J] [PerfectRing K p]
  {E : Slot J s → Scalar I s K} {limit : Slot I s → ℕ}

lemma simple_ext {g : Scalar I s K} (hd : D < p^(s+1))
    (hf : f ∈ through I s p D K) (hg : g ∈ through I s p D K)
    (h : ∀ x, weight (wt p) x ≤ D → pairing p K (mon K x) f = pairing p K (mon K x) g) :
    f = g := by
  apply ext_right hd hf hg
  intro v hv
  rw [raw v,map_sum,LinearMap.sum_apply,LinearMap.sum_apply]
  apply sum_congr rfl
  intro x hx
  rw [map_smul,LinearMap.smul_apply,LinearMap.smul_apply,h _ (belongs.mp hv _ hx)]

def transpose (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit) :
    Scalar J s K →ₗ[K] Scalar I s K :=
  (WittDual.convert hd).comp (((pairing p K).comp R.L).flip)

omit [Fintype J] in
lemma small (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit) (f : Scalar J s K) :
    transpose hd R f ∈ through I s p D K := convert_small hd _

omit [Fintype J] in
lemma by_pairs (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (h : u ∈ through I s p D K) (f : Scalar J s K) :
    pairing p K u (transpose hd R f) = pairing p K (R.L u) f :=
  represents hd _ h

omit [Fintype J] in
lemma keep_one (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit) :
    transpose hd R 1 = 1 := by
  have h : (1 : Scalar I s K) ∈ through I s p D K :=
    (Bound.one _).mono (Nat.cast_nonneg _)
  apply simple_ext hd (small hd R 1) h
  intro x hx
  rw [by_pairs hd R (basis_mem K hx)]
  by_cases he : weight (wt p) x = 0
  · rw [weight_zero he,show mon K (0 : Expn I s) = 1 from rfl,R.unit,pair_one,pair_one]
    simp
  have hh : (1 : Scalar J s K) ∈ through J s p 0 K :=
    (Bound.one _).mono (Nat.cast_nonneg _)
  have h' : (1 : Scalar I s K) ∈ through I s p 0 K :=
    (Bound.one _).mono (Nat.cast_nonneg _)
  rw [mismatch (R.grade (basis_one K (wt p) x)) hh (Nat.pos_of_ne_zero he),
    too_heavy h' (Nat.pos_of_ne_zero he)]

omit [Fintype J] in
lemma by_degree (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (hu : Layer (wt p) d u) {f : Scalar J s K} (hf : f ∈ through J s p D K) :
    pairing p K u (transpose hd R f) = pairing p K (R.L u) f := by
  rcases le_or_gt d D with h|h
  · exact by_pairs hd R (inside hu h) _
  rw [mismatch hu (small hd R _) h,mismatch (R.grade hu) hf h]

omit [Fintype J] in
theorem interchange (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (hE : ∀ i, Layer (wt p) (wt p i) (E i))
    {f : Scalar J s K} (hf : f ∈ through J s p D K) (i : Slot J s) :
    action p K (E i) (transpose hd R f) = transpose hd R (jet p (key p i) f) := by
  apply simple_ext hd (action_small _ (small hd R f)) (small hd R _)
  intro x hx
  rw [← paired,mul_comm,by_pairs hd R (basis_mem K hx),← operate,← paired,
    mul_comm (R.L (mon K x))]
  have hh := basis_one K (wt p) x
  rcases le_or_gt (wt p i + weight (wt p) x) D with h|h
  · rw [by_pairs hd R (inside (mul_at (hE i) hh) h),R.act i hh h]
  rw [mismatch (mul_at (hE i) hh) (small hd R _) h,
    mismatch (mul_at (variable_at K (wt p) i) (R.grade hh)) hf h]

end
end PairLayers
