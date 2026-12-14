import DualSupport
import LocalInverse

/- Integer matrices on Witt vectors. Pullback preserves the
grading and the canonical distributions have triangular images. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
namespace WittEncoding
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual WittEvaluation JetBounds WittTools
open WittGrading (Gr vars place)
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K R : Type} [Fintype J] [Field K] [CommRing R]
  {s p D : ℕ} [Fact p.Prime] {A : I → J → ℤ}

def encode (A : I → J → ℤ) (z : Points J p s R) : Points I p s R :=
  fun i => ∑ j, (A i j : W p (s+1) R) * z j

def pull (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] (A : I → J → ℤ) :
    Scalar I s K →ₐ[K] Scalar J s K :=
  WittGrading.subst (encode A (vars p (s+1) K))

lemma pull_at (A : I → J → ℤ) (z : Points J p s K) (f : Scalar I s K) :
    run (RingHom.id K) z (pull p s K A f) = run (RingHom.id K) (encode A z) f := by
  change run _ z (run C (encode A (vars p (s+1) K)) f) = _
  rw [run_nat]
  have hc : (run (RingHom.id K) z).comp C = RingHom.id K :=
    RingHom.ext (run_C _ z)
  simp only [encode,map_sum,map_mul,map_intCast,change_run,hc]
  rfl

lemma at_zero (p : ℕ) [Fact p.Prime] (f : Scalar I s K) :
    run (RingHom.id K) (0 : Points I p s K) f = f.coeff 0 := by
  rw [← shift_null]
  simp only [shift,Pi.zero_apply,map_zero,add_zero,run_vars]

lemma pull_null (p : ℕ) [Fact p.Prime] (A : I → J → ℤ) (f : Scalar I s K) :
    (pull p s K A f).coeff 0 = f.coeff 0 := by
  rw [← at_zero p,pull_at,← at_zero p f]
  have he : encode A (0 : Points J p s K) = 0 := by ext i; simp [encode]
  rw [he]

lemma translate [Infinite K] (A : I → J → ℤ) (z : Points J p s K) (f : Scalar I s K) :
    shift z (pull p s K A f) = pull p s K A (shift (encode A z) f) := by
  apply run_ext p
  intro x
  rw [shift_run,pull_at,pull_at,shift_run]
  unfold encode
  simp only [map_sum,map_mul,map_intCast,mul_add,sum_add_distrib]

lemma base_pull (p : ℕ) [Fact p.Prime] (A : I → J → ℤ) (i : I) :
    pull p s K A (X (i,0)) = ∑ j, (A i j : Scalar J s K) * X (j,0) := by
  rw [pull,WittGrading.subst_X,← base_apply]
  simp only [encode,map_sum,map_mul,map_intCast,base_apply,WittGrading.coeff_vars]

variable [CharP K p] [Infinite K]

lemma preserve (p : ℕ) [Fact p.Prime] [CharP K p] (A : I → J → ℤ) (a : ℤ)
    {d : ℤ} {f : Scalar I s K} (h : Bound (place (fun _ => a) 0 p) d f) :
    Bound (place (fun _ => a) 0 p) d (pull p s K A f) := by
  apply WittGrading.substitute h
  intro i
  apply Gr.sum _ le_rfl
  intro j _
  exact ((Gr.int _ le_rfl _).mul (Gr.indet (u:=fun _ => a) j) le_rfl).mono (by simp)

lemma pull_grade (p : ℕ) [Fact p.Prime] [CharP K p] (A : I → J → ℤ)
    {x : Expn J s} {y : Expn I s}
    (h : x ∈ (pull p s K A (mon K y)).support) :
    weight (wt p) x = weight (wt p) y := by
  have h₁ : weight (deg p) x ≤ weight (deg p) y := preserve p A 1 (atom _ y 1) _ h
  have h₂ : weight (low p) x ≤ weight (low p) y := preserve p A (-1) (atom _ y 1) _ h
  rw [low_eq,low_eq] at h₂
  have he := le_antisymm h₁ (neg_le_neg_iff.mp h₂)
  rwa [w_deg,w_deg,Nat.cast_inj] at he

omit [CharP K p] [Infinite K] in
lemma nonzero_key (p : ℕ) [Fact p.Prime] (i : Slot I s) : 0 ≠ key p i := by
  intro he
  have h := key_weight p i
  rw [← he,map_zero] at h
  exact (pow_ne_zero i.2.val (Fact.out : Nat.Prime p).ne_zero) h.symm

omit [CharP K p] in
lemma act_constant (p : ℕ) [Fact p.Prime] (u : Scalar I s K) (a : K) :
    action p K u (C a) = C (u.coeff 0 * a) := by
  induction u using MvPolynomial.induction_on with
  | C c => rw [constant,coeff_C,ite_eq_left rfl,smul_eq_C_mul,map_mul]
  | add u v hu hv =>
    rw [map_add,LinearMap.add_apply,hu,hv,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,add_mul,map_add]
  | mul_X u i ih =>
    have hz : jet p (key p i) (C a) = (0 : Scalar I s K) := by
      simp only [jet,series,run_C,RingHom.comp_apply,coeff_C,ite_eq_right (nonzero_key p i)]
    rw [map_mul,Module.End.mul_apply,operate,hz,map_zero,← constantCoeff_eq,
      map_mul constantCoeff,constantCoeff_X,mul_zero,zero_mul,map_zero]

def basic (p : ℕ) (K : Type) [Field K] (i : Slot I s) : Scalar I s K :=
  X (i.1,0) ^ (p^i.2.val)

omit [Infinite K] in
lemma single (i j : Slot I s) :
    jet p (key p i) (basic p K j) = if j = i then 1 else 0 := by
  have he : series C (WittGrading.vars p (s+1) K) (X (j.1,0)) =
      (X (j.1,0) + C (X (j.1,0)) : MvPolynomial (Slot I s) (Scalar I s K)) := by
    rw [series,run_X,← base_apply,map_add,base_apply,base_apply,change_apply]
    rfl
  rw [jet,basic,show series C (vars p (s+1) K) (X (j.1,0) ^ p ^ j.2.val) =
      (series C (vars p (s+1) K) (X (j.1,0))) ^ p ^ j.2.val from map_pow _ _ _,he,
    add_pow_char_pow,← map_pow,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_C,ite_eq_right (nonzero_key p i),add_zero,
    coeff_X_pow]
  have hp := (Fact.out : Nat.Prime p)
  have h : (Finsupp.single (j.1, (0:Fin (s+1))) (p^j.2.val) = key p i) ↔ j = i := by
    constructor
    · intro hx
      rw [key,Finsupp.single_eq_single_iff] at hx
      rcases hx with h|h
      · exact Prod.ext (Prod.mk.inj h.1).1 (Fin.ext (Nat.pow_right_injective hp.two_le h.2))
      exact absurd h.1 (pow_ne_zero _ hp.ne_zero)
    rintro rfl
    rfl
  simp only [h]

lemma first_part (p : ℕ) [Fact p.Prime] [CharP K p] (u : Scalar I s K) (j : Slot I s) :
    pairing p K u (basic p K j) = u.coeff (Finsupp.single j 1) := by
  induction u using MvPolynomial.induction_on with
  | C c =>
    change (action p K (C c) (basic p K j)).coeff 0 = _
    rw [constant,coeff_smul,basic,coeff_X_pow]
    have hn : 0 ≠ Finsupp.single j (1:ℕ) := by
      intro he
      simpa using DFunLike.congr_fun he j
    simp [coeff_C,(Fact.out : Nat.Prime p).ne_zero,hn]
  | add u v hu hv => rw [map_add,LinearMap.add_apply,hu,hv,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  | mul_X u i ih =>
    rw [paired,operate,single,coeff_mul_X']
    by_cases hi : j = i
    · subst i
      rw [ite_eq_left rfl,ite_eq_left (by simp),tsub_self]
      change (action p K u 1).coeff 0 = _
      rw [← map_one (C : K →+* Scalar I s K),act_constant,mul_one,coeff_C,ite_eq_left rfl]
    simp [hi,Ne.symm hi]

omit [Infinite K] in
lemma first_image (p : ℕ) [Fact p.Prime] [CharP K p] (A : I → J → ℤ) (i : I) (j : J)
    (t : Fin (s+1)) :
    (pull p s K A (basic p K (i,t))).coeff (key p (j,t)) = (A i j : K) := by
  rw [basic,map_pow,base_pull,sum_pow_char_pow,coeff_sum]
  have ha (a : J) : ((A i a : Scalar J s K) * X (a,0)) ^ p ^ t.val =
      C (A i a : K) * X (a,0) ^ p ^ t.val := by
    rw [mul_pow,← iterateFrobenius_def,map_intCast,map_intCast]
  simp_rw [ha,coeff_C_mul]
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · simp [coeff_X_pow,key]
  intro a _ ha'
  rw [coeff_X_pow,ite_eq_right,mul_zero]
  have hp := (Fact.out : Nat.Prime p)
  simp [key,Finsupp.single_eq_single_iff,ha',hp.ne_zero]

end
end WittEncoding
