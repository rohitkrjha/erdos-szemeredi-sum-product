import WittTangents

set_option autoImplicit false
set_option maxHeartbeats 350000
namespace RootJets
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open WittTangents
open SlotCounts (Slot Expn)
open Finsupp (weight)
variable {ι K : Type} [Field K] {p s : ℕ} [Fact p.Prime]
variable {f g : Scalar ι s K} {d e : ℤ}

variable [CharP K p]

omit [Fact p.Prime] in
lemma p_factor (h : ∀ i, pderiv i f = 0) {x : Expn ι s} (hx : x ∈ f.support) (i : Slot ι s) :
    p ∣ x i := by
  by_cases he : x i = 0
  · simp [he]
  let y := x - Finsupp.single i 1
  have heq : y + Finsupp.single i 1 = x := tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero he))
  have ht : f.coeff x * (x i : K) = 0 := by
    have hz := coeff_pderiv (i := i) f y
    rw [h,heq] at hz
    have hy : x i = y i + 1 := by simpa using (DFunLike.congr_fun heq i).symm
    rw [hy,Nat.cast_add,Nat.cast_one]
    exact hz.symm
  exact (CharP.cast_eq_zero_iff K p _).mp ((mul_eq_zero.mp ht).resolve_left
    (mem_support_iff.mp hx))

lemma extract_root [Fintype ι] [PerfectRing K p] (h : ∀ i, pderiv i f = 0) :
    ∃ g : Scalar ι s K, g ^ p = f := by
  let d (x : Expn ι s) := Finsupp.equivFunOnFinite.symm (fun i => x i / p)
  let a (x : Expn ι s) := (frobeniusEquiv K p).symm (f.coeff x)
  refine ⟨∑ x ∈ f.support, monomial (d x) (a x),?_⟩
  rw [← map_frobenius_expand,map_sum,map_sum]
  conv_rhs => rw [← support_sum_monomial_coeff f]
  apply sum_congr rfl
  intro x hx
  have he : p • d x = x := by
    ext i
    simp [d,Nat.mul_div_cancel' (p_factor (p := p) h hx i)]
  rw [expand_monomial,he,map_monomial]
  exact congrArg (monomial x) ((frobeniusEquiv K p).apply_symm_apply _)

lemma unpower {v : Slot ι s → ℤ} (hf : Bound v (p*d) (f^p)) : Bound v d f := by
  intro x hx
  have hp := (Fact.out : Nat.Prime p).pos
  have he : p • x ∈ (f^p).support := by
    rw [mem_support_iff,← map_frobenius_expand,coeff_map,coeff_expand_smul p hp.ne']
    exact pow_ne_zero _ (mem_support_iff.mp hx)
  have hh := hf _ he
  rw [map_nsmul,nsmul_eq_mul] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

lemma unpower_high {z : Points ι p s K} (h : High z (p*d) (f^p)) : High z d f := by
  rw [High,map_pow,← mul_neg] at h
  exact unpower h

omit [CharP K p] in
lemma T_zero (k : Slot ι s) : T p k (0 : Scalar ι s K) = 0 := jet_nil _ _

omit [CharP K p] in
lemma T_add (k : Slot ι s) (f g : Scalar ι s K) :
    T p k (f+g) = T p k f + T p k g := jet_add _ _ _ _

omit [CharP K p] in
lemma T_sub (k : Slot ι s) (f g : Scalar ι s K) :
    T p k (f-g) = T p k f - T p k g := by
  apply eq_sub_iff_add_eq.mpr
  rw [← T_add,sub_add_cancel]

omit [CharP K p] in
lemma T_C (k : Slot ι s) (a : K) : T p k (C a) = 0 := by
  have h : 0 ≠ Finsupp.single k (1:ℕ) := by
    intro he
    simpa using DFunLike.congr_fun he k
  simp [T,jet,series,run_C,coeff_C,h]

variable [Infinite K]

omit [CharP K p] in
lemma T_mul (k : Slot ι s) (f g : Scalar ι s K) :
    T p k (f*g) = f*T p k g + T p k f*g := jet_mul _ _ _ _

omit [CharP K p] in
lemma T_comm (i j : Slot ι s) (f : Scalar ι s K) : T p i (T p j f) = T p j (T p i f) :=
  jet_commute _ _ _ _

lemma T_high {z : Points ι p s K} (h : High z d f) (i : ι) (j : Fin (s+1)) :
    High z (d - (p:ℤ)^j.val) (T p (i,j) f) := by
  simpa only [T,Finsupp.weight_single,one_smul,deg,place,zero_mul,add_zero,one_mul]
    using h.jet (Finsupp.single (i,j) 1)

lemma T_bound (h : Bound (deg p) d f) (i : ι) (j : Fin (s+1)) :
    Bound (deg p) (d - (p:ℤ)^j.val) (T p (i,j) f) := by
  simpa only [T,Finsupp.weight_single,one_smul,deg,place,zero_mul,add_zero,one_mul]
    using jet_bound (p := p) 1 h (Finsupp.single (i,j) 1)

variable [Fintype ι]
omit [CharP K p] in
lemma chain (k : Slot ι s) (f : Scalar ι s K) :
    T p k f = ∑ i, T p k (X i) * pderiv i f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [T_C]
  | add f g hf hg => simp only [T_add,hf,hg,map_add,mul_add,sum_add_distrib]
  | mul_X f j hf =>
    rw [T_mul,hf]
    simp only [pderiv_mul,pderiv_X,Pi.single_apply,mul_add,sum_add_distrib,
      ← mul_assoc,← sum_mul]
    simp [mul_comm,add_comm]

omit [CharP K p] [Infinite K] [Fintype ι] in
lemma T_at_zero (i j : Slot ι s) : run (RingHom.id K) (0 : Points ι p s K) (T p i (X j)) =
    if i = j then 1 else 0 := by
  rw [T,at_jet]
  have h : shift (0 : Points ι p s K) (X j) = X j := by
    simp only [shift,Pi.zero_apply,map_zero,add_zero,run_vars]
  rw [h,coeff_X]
  simp [Finsupp.single_eq_single_iff,eq_comm]

omit [CharP K p] in
lemma ordinary (h : ∀ i, T p i f = 0) : ∀ i, pderiv i f = 0 := by
  let M : Matrix (Slot ι s) (Slot ι s) (Scalar ι s K) := Matrix.of fun i j => T p i (X j)
  let L := run (RingHom.id K) (0 : Points ι p s K)
  have hM : L.mapMatrix M = 1 := by
    ext i j : 1
    rw [Matrix.one_apply]
    exact T_at_zero _ _
  have hn : M.det ≠ 0 := by
    intro he
    have hf := L.map_det M
    rw [he,hM,Matrix.det_one,map_zero] at hf
    exact zero_ne_one hf
  have he : M.mulVec (fun i => pderiv i f) = 0 := by
    funext i
    exact (chain i f (p := p)).symm.trans (h i)
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hn he)

lemma root [PerfectRing K p] (h : ∀ i, T p (i,0) f = 0) : ∃ g, g ^ p = f := by
  apply extract_root
  apply ordinary (p := p)
  rintro ⟨i,j⟩
  rw [← power_base]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (pow_ne_zero j.val (Fact.out : Nat.Prime p).ne_zero)
  rw [hn,Function.iterate_succ_apply,h]
  exact Function.iterate_fixed (T_zero _) n
end
end RootJets
