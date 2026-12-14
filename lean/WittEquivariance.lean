import PairLayers
import DecodingMatrices

/- Equivariance of the transpose, and hence compatibility with
all polynomial jets at the encoded point. -/
set_option autoImplicit false
set_option maxHeartbeats 1420000
namespace WittEquivariance
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual WittEvaluation JetBounds WittEncoding
  GradedRetraction EncodedTests PairLayers
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] [Infinite K]
  {p s D r : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {E : Slot J s → Scalar I s K} {limit : Slot I s → ℕ} {A : I → J → ℤ}

omit [Fintype I] [Fintype J] [PerfectRing K p] [CharP K p] in
lemma swap (p : ℕ) [Fact p.Prime] (u v f : Scalar I s K) :
    action p K u (action p K v f) = action p K v (action p K u f) := by
  rw [← Module.End.mul_apply,← map_mul,mul_comm,map_mul,Module.End.mul_apply]

lemma rest (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (hE : ∀ i, Layer (wt p) (wt p i) (E i))
    (he : ∀ i f, pairing p K (E i) f = (pull p s K A f).coeff (key p i))
    {f : Scalar J s K} (hf : f ∈ through J s p D K)
    {u : Scalar I s K} (hu : u ∈ through I s p D K) :
    pull p s K A (action p K u (transpose hd R f)) = action p K (R.L u) f := by
  have ht : pull p s K A (action p K u (transpose hd R f)) ∈ through J s p D K :=
    preserve p A 1 (action_small u (small hd R _))
  apply simple_ext hd ht (action_small _ hf)
  intro x hx
  clear hx ht
  induction x using on_exponents generalizing f with
  | zero =>
    rw [show mon K (0 : Expn J s) = 1 from rfl,pair_one,pair_one,pull_null]
    exact by_pairs hd R hu f
  | next x i ih =>
    rw [mon,monomial_add_single,pow_one,paired,paired,operate,operate,
      EncodedTests.derivative A i _ (he i),swap,interchange hd R hE hf,
      DistributionBasis.moves]
    have hi : jet p (key p i) f ∈ through J s p D K := by
      rw [← operate]
      exact action_small _ hf
    exact ih hi

theorem equivariant (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (hE : ∀ i, Layer (wt p) (wt p i) (E i))
    (he : ∀ i f, pairing p K (E i) f = (pull p s K A f).coeff (key p i))
    {f : Scalar J s K} (hf : f ∈ through J s p D K) (z : Points J p s K) :
    shift (encode A z) (transpose hd R f) = transpose hd R (shift z f) := by
  apply ext_right hd (LocalInverse.shift_bound _ (small hd R _)) (small hd R _)
  intro u hu
  rw [by_pairs hd R hu]
  change (action p K u (shift (encode A z) (transpose hd R f))).coeff 0 =
    (action p K (R.L u) (shift z f)).coeff 0
  rw [← displace,← displace,shift_null,shift_null,← pull_at,rest hd R hE he hf hu]

omit [Fintype J] in
lemma low_ok (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    {f : Scalar J s K} {b : ℤ} (hf : Bound (low p) b f) :
    Bound (low p) b (transpose hd R f) := by
  intro x hx
  obtain ⟨y,hy,hn⟩ := DualSupport.on_right hd (small hd R _) hx
  have hD := hy.le.trans (belongs.mp (small hd R _) _ hx)
  rw [by_pairs hd R (basis_mem K hD),raw f,map_sum] at hn
  obtain ⟨z,hz,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [map_smul] at he
  have he' : pairing p K (R.L (mon K y)) (mon K z) ≠ 0 := by
    intro he'; exact he (by rw [he',smul_zero])
  rw [raw (R.L (mon K y)),map_sum,LinearMap.sum_apply] at he'
  obtain ⟨v,hv,hc⟩ := exists_ne_zero_of_sum_ne_zero he'
  rw [map_smul,LinearMap.smul_apply] at hc
  have hm : value p (mon K v) (mon K z) ≠ 0 := by
    intro h
    have h' : pairing p K (mon K v) (mon K z) = 0 := h
    exact hc (by rw [h',smul_zero])
  have ht : weight (wt p) z = weight (wt p) x :=
    (equal_weight hm).symm.trans ((R.grade (basis_one K (wt p) y) _ hv).trans hy)
  have hb := hf _ hz
  rw [low_eq,w_deg,ht] at hb
  rwa [low_eq,w_deg]

theorem jet_ok (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (hE : ∀ i, Layer (wt p) (wt p i) (E i))
    (he : ∀ i f, pairing p K (E i) f = (pull p s K A f).coeff (key p i))
    {f : Scalar J s K} (hf : f ∈ through J s p D K) {z : Points J p s K} {b : ℤ}
    (h : High z b f) : High (encode A z) b (transpose hd R f) := by
  rw [High,equivariant hd R hE he hf]
  exact low_ok hd R h

end
end WittEquivariance
