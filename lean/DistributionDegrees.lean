import DistributionBasis

/- The pairing of distributions with functions is homogeneous
for each channel separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1030000
namespace DistributionDegrees
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittTools PivotEnergy
  WittEvaluation JetBounds DistributionBasis
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I K : Type} [Field K] {s p : ℕ} [Fact p.Prime]
  {f : Scalar I s K} {x : Expn I s} {d : ℤ}

def mon {α : Type} (K : Type) [Field K] (x : α →₀ ℕ) := monomial x (1:K)

def score (p : ℕ) (a : I → ℤ) : Slot I s → ℤ := WittGrading.place a 0 p

lemma single_score (p : ℕ) (a : I → ℤ) (i : Slot I s) :
    weight (score p a) (key p i) = score p a i := by
  simp [score,WittGrading.place,key,Finsupp.weight_single,mul_comm]

variable [CharP K p] [Infinite K]

lemma lower_degree (a : I → ℤ) (hf : Bound (score p a) d f)
    (x : Expn I s) :
    Bound (score p a) (d - weight (score p a) x) (jet p x f) := by
  let w : Slot I s → ℤ := score p a
  have h : Bound (Sum.elim w w) d (JetBounds.together p f) := by
    refine WittGrading.substitute hf (g := fun i =>
      branch p s K Sum.inl i + branch p s K Sum.inr i) ?_
    intro i
    apply WittGrading.Gr.add _ _ le_rfl
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inl (i,j))
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inr (i,j))
  rw [jet,← together_series]
  exact PairedVariables.pair_bound h x

lemma act_degree (a : I → ℤ) (hf : Bound (score p a) d f)
    (x : Expn I s) :
    Bound (score p a) (d - weight (score p a) x) (action p K (mon K x) f) := by
  induction x using on_exponents generalizing f d with
  | zero =>
    have h : mon K (0 : Expn I s) = 1 := rfl
    rw [h,map_one,Module.End.one_apply,map_zero,sub_zero]
    exact hf
  | next x i ih =>
    rw [mon,monomial_add_single,pow_one,map_mul,Module.End.mul_apply,operate,
      map_add,Finsupp.weight_single,one_smul,add_comm (weight _ x),← sub_sub]
    apply ih
    simpa only [single_score] using lower_degree a hf (key p i)

lemma score_le (a : I → ℤ) (hf : Bound (score p a) d f)
    (h : value p (mon K x) f ≠ 0) : weight (score p a) x ≤ d := by
  have he := act_degree a hf x 0 (mem_support_iff.mpr h)
  rw [map_zero] at he
  omega

lemma equal_score (a : I → ℤ) {y : Expn I s}
    (h : value p (mon K x) (mon K y) ≠ 0) :
    weight (score p a) x = weight (score p a) y := by
  refine le_antisymm (score_le a (atom _ _ 1) h) ?_
  have he : (score p (fun i => -a i) : Slot I s → ℤ) =
      fun i => (-1) * (score p a i) := by
    funext i
    simp [score,WittGrading.place]
  have hh := score_le (fun i => -a i) (atom _ _ 1) h
  rw [he,stat_mul,stat_mul] at hh
  omega

lemma equal_weight {y : Expn I s}
    (h : value p (mon K x) (mon K y) ≠ 0) : weight (wt p) x = weight (wt p) y := by
  have he : weight (deg p) x = weight (deg p) y :=
    equal_score (fun _ => 1) h
  rwa [w_deg,w_deg,Nat.cast_inj] at he

def pairing (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] :
    Scalar I s K →ₗ[K] Scalar I s K →ₗ[K] K where
  toFun u := (lcoeff K 0).comp (action p K u)
  map_add' u v := by rw [map_add,LinearMap.comp_add]
  map_smul' c u := by rw [map_smul,LinearMap.comp_smul]; rfl

omit [CharP K p] in
lemma pair_one (p : ℕ) [Fact p.Prime] (f : Scalar I s K) :
    pairing p K 1 f = f.coeff 0 := by
  change (action p K 1 f).coeff _ = _
  rw [map_one,Module.End.one_apply]

omit [CharP K p] in
lemma paired (p : ℕ) [Fact p.Prime] (u v f : Scalar I s K) :
    pairing p K (u*v) f = pairing p K u (action p K v f) := by
  change (action p K (u*v) f).coeff 0 = _
  rw [map_mul,Module.End.mul_apply]
  rfl

omit [CharP K p] in
lemma pair_X (p : ℕ) [Fact p.Prime] (i : Slot I s) (f : Scalar I s K) :
    pairing p K (X i) f = f.coeff (key p i) := by
  change (action p K (X i) f).coeff 0 = _
  rw [operate]
  have hu (g : Scalar I s K) :
      run (RingHom.id K) (0 : Points I p s K) g = g.coeff 0 := by
    rw [← shift_null]
    simp only [shift,Pi.zero_apply,map_zero,add_zero,run_vars]
  rw [← hu,at_jet]
  simp only [shift,Pi.zero_apply,map_zero,add_zero,run_vars]

omit [CharP K p] [Infinite K] in
lemma raw (f : Scalar I s K) :
    f = ∑ x ∈ f.support, f.coeff x • mon K x := by
  conv_lhs => rw [as_sum f]
  exact sum_congr rfl (fun x _ => by rw [mon,smul_eq_C_mul,C_mul_monomial,mul_one])

variable [Fintype I] [PerfectRing K p]

theorem unique {n : ℕ} (hn : n ≤ p^(s+1)) (hd : Bound (deg p) ((n:ℤ)-1) f)
    (h : ∀ x : Expn I s, pairing p K (mon K x) f = 0) : f = 0 := by
  induction n generalizing f with
  | zero =>
    ext x
    change f.coeff x = 0
    apply notMem_support_iff.mp
    intro hx
    have he := hd _ hx
    rw [w_deg] at he
    omega
  | succ n ih =>
    have hh : Blind p (s+1) f := by
      intro i j hj
      let a : Slot I s := (i,⟨j,hj⟩)
      apply ih (Nat.le_of_succ_le hn)
      · have hu : Bound (deg p) (((↑(n+1:ℕ):ℤ)-1)-weight (deg p) (key p a))
            (jet p (key p a) f) := jet_bound 1 hd _
        apply hu.mono
        rw [w_deg,key_weight]
        have hp : 0 < wt p a := pow_pos (Fact.out : Nat.Prime p).pos _
        omega
      intro x
      have he := h (x+Finsupp.single a 1)
      rw [mon,monomial_add_single,pow_one,paired,operate] at he
      exact he
    obtain ⟨a,rfl⟩ := constants hh (fun x hx => by
      have he := hd _ hx
      rw [w_deg] at he
      omega)
    have he := h 0
    rw [show mon K (0 : Expn I s) = 1 from rfl,pair_one,coeff_C,ite_eq_left rfl] at he
    rw [he,map_zero]

end
end DistributionDegrees
