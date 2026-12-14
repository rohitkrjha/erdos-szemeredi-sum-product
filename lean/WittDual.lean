import DistributionDegrees

/- Perfect pairings below the first omitted weight. We use a
single finite dimensional space on each side. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace WittDual
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I K : Type} [Field K] {s p D : ℕ} [Fact p.Prime]
  {u f : Scalar I s K} {x : Expn I s}

def through (I : Type) (s p D : ℕ) (K : Type) [Field K] : Submodule K (Scalar I s K) where
  carrier := {f | Bound (deg p) D f}
  zero_mem' := Bound.zero _ _
  add_mem' h h' := Bound.add h h'
  smul_mem' c f h := by
    rw [smul_eq_C_mul]
    exact ((Bound.const _ c).mul h).mono (by omega)

omit [Fact p.Prime] in
lemma belongs : f ∈ through I s p D K ↔ ∀ x ∈ f.support, weight (wt p) x ≤ D := by
  change Bound _ _ _ ↔ _
  simp only [Bound,w_deg,Nat.cast_le]

omit [Fact p.Prime] in
lemma basis_mem (K : Type) [Field K] (h : weight (wt p) x ≤ D) :
    mon K x ∈ through I s p D K :=
  (atom _ x 1).mono (by rw [w_deg,Nat.cast_le]; exact h)

lemma each (h : weight (wt p) x ≤ D) (i : Slot I s) : x i ≤ D := by
  by_cases hi : x i = 0
  · rw [hi]; exact Nat.zero_le _
  have hp := (Fact.out : Nat.Prime p).pos
  apply le_trans _ h
  rw [Finsupp.weight_apply,Finsupp.sum]
  refine le_trans ?_ (single_le_sum (f:=fun i => x i • wt p i) (fun _ _ => Nat.zero_le _)
    (Finsupp.mem_support_iff.mpr hi))
  rw [smul_eq_mul]
  exact Nat.le_mul_of_pos_right _ (pow_pos hp _)

variable [Fintype I]

instance through_finite : Module.Finite K (through I s p D K) := by
  let F := through I s p D K
  let E := Slot I s → Fin (D+1)
  let fromE : E → Expn I s := fun a => Finsupp.equivFunOnFinite.symm (fun i => (a i).val)
  let L : F →ₗ[K] (E → K) := LinearMap.pi (fun a => (lcoeff K (fromE a)).comp F.subtype)
  apply Module.Finite.of_injective L
  rw [injective_iff_map_eq_zero]
  intro f hf
  apply Subtype.ext
  ext x
  change f.val.coeff x = 0
  by_cases hx : x ∈ f.val.support
  · let a : E := fun i => ⟨x i,Nat.lt_succ_of_le (each (belongs.mp f.property x hx) i)⟩
    have he : x = fromE a := by ext i; rfl
    rw [he]
    exact congrFun hf a
  exact notMem_support_iff.mp hx

variable [Infinite K] [CharP K p] [PerfectRing K p]

omit [Fintype I] [PerfectRing K p] in
lemma too_heavy (h : f ∈ through I s p D K) (hx : D < weight (wt p) x) :
    pairing p K (mon K x) f = 0 := by
  by_contra hn
  have hh := score_le (d:=(D:ℤ)) (fun _ => 1) h hn
  change weight (deg p) x ≤ _ at hh
  rw [w_deg,Nat.cast_le] at hh
  exact hx.not_ge hh

omit [Fintype I] [PerfectRing K p] in
lemma too_large (h : u ∈ through I s p D K) (hx : D < weight (wt p) x) :
    pairing p K u (mon K x) = 0 := by
  conv_lhs => arg 1; rw [raw u]
  rw [map_sum,LinearMap.sum_apply]
  apply sum_eq_zero
  intro y hy
  rw [map_smul,LinearMap.smul_apply]
  have he : pairing p K (mon K y) (mon K x) = 0 := by
    by_contra hn
    exact hx.not_ge ((equal_weight hn) ▸ (belongs.mp h _ hy))
  rw [he,smul_zero]

abbrev Domain (I : Type) (s p D : ℕ) (K : Type) [Field K] := ↥(through I s p D K)

def restricted (I : Type) (s p D : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] :
    Domain I s p D K →ₗ[K] Domain I s p D K →ₗ[K] K :=
  (pairing p K).compl₁₂ (through I s p D K).subtype (through I s p D K).subtype

lemma full (hd : D < p^(s+1)) :
    Function.Bijective (restricted I s p D K).flip := by
  have hi : Function.Injective (restricted I s p D K).flip := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    apply DistributionDegrees.unique (n:=D+1) hd
    · simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      exact f.property
    intro x
    rcases le_or_gt (weight (wt p) x) D with hx|hx
    · exact DFunLike.congr_fun hf ⟨mon K x,basis_mem K hx⟩
    exact too_heavy f.property hx
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

lemma dual_full (hd : D < p^(s+1)) :
    Function.Bijective (restricted I s p D K) := by
  have hi : Function.Injective (restricted I s p D K) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    apply Subtype.ext
    ext x
    obtain ⟨f,hf⟩ := (full (I:=I) (K:=K) hd).2
      ((lcoeff K x).comp (through I s p D K).subtype)
    exact (DFunLike.congr_fun hf u).symm.trans (DFunLike.congr_fun hu f)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi⟩

def convert (hd : D < p^(s+1)) :
    (Scalar I s K →ₗ[K] K) →ₗ[K] Scalar I s K :=
  let V := through I s p D K
  let E := LinearEquiv.ofBijective _ (full (I:=I) (K:=K) hd)
  V.subtype.comp (E.symm.toLinearMap.comp (LinearMap.lcomp K K V.subtype))

lemma convert_small (hd : D < p^(s+1)) (F : Scalar I s K →ₗ[K] K) :
    convert hd F ∈ through I s p D K :=
  (LinearEquiv.ofBijective _ (full (I:=I) (K:=K) hd) |>.symm
    (F.comp (through I s p D K).subtype)).property

lemma represents (hd : D < p^(s+1)) (F : Scalar I s K →ₗ[K] K)
    (h : u ∈ through I s p D K) : pairing p K u (convert hd F) = F u :=
  DFunLike.congr_fun ((LinearEquiv.ofBijective _ (full (I:=I) (K:=K) hd)).apply_symm_apply
    (F.comp (through I s p D K).subtype)) ⟨u,h⟩

lemma expression (hd : D < p^(s+1)) (F : Scalar I s K →ₗ[K] K) :
    ∃ u ∈ through I s p D K, ∀ f ∈ through I s p D K, pairing p K u f = F f := by
  obtain ⟨u,hu⟩ := (dual_full hd).2 (F.comp (through I s p D K).subtype)
  exact ⟨u,u.property,fun f hf => DFunLike.congr_fun hu ⟨f,hf⟩⟩

lemma ext_right {g : Scalar I s K} (hd : D < p^(s+1))
    (hf : f ∈ through I s p D K) (hg : g ∈ through I s p D K)
    (h : ∀ u ∈ through I s p D K, pairing p K u f = pairing p K u g) : f = g := by
  have he : (restricted I s p D K).flip ⟨f,hf⟩ = (restricted I s p D K).flip ⟨g,hg⟩ :=
    LinearMap.ext fun u => h u.val u.property
  exact congrArg Subtype.val ((full hd).1 he)

lemma ext_left {v : Scalar I s K} (hd : D < p^(s+1))
    (hu : u ∈ through I s p D K) (hv : v ∈ through I s p D K)
    (h : ∀ f ∈ through I s p D K, pairing p K u f = pairing p K v f) : u = v := by
  have he : restricted I s p D K ⟨u,hu⟩ = restricted I s p D K ⟨v,hv⟩ :=
    LinearMap.ext fun f => h f.val f.property
  exact congrArg Subtype.val ((dual_full hd).1 he)

end
end WittDual
