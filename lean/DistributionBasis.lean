import RootJets

/- The distributions extracting p-power exponents of the zeroth
slot have no joint kernel except the constants in weights below
the first omitted digit. The proof takes successive Frobenius roots. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace DistributionBasis
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittTools
  PivotEnergy WittEvaluation JetBounds WittTangents RootJets
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I K : Type} [Field K] {s p n : ℕ} [Fact p.Prime]
  {f : Scalar I s K} {x : Expn I s}

def key (p : ℕ) (i : Slot I s) : Expn I s := Finsupp.single (i.1,0) (p^i.2.val)

lemma key_weight (p : ℕ) (i : Slot I s) :
    weight (wt p) (key p i) = wt p i := by
  simp [key,wt,Finsupp.weight_single]

lemma coeff_step (p : ℕ) [Fact p.Prime] [CharP K p] (f : Scalar I s K) (x : Expn I s) :
    jet p (p • x) (f^p) = (jet p x f)^p := by
  rw [jet,series,map_pow,← map_frobenius_expand,coeff_map,
    coeff_expand_smul p (Fact.out : Nat.Prime p).ne_zero]
  rfl

def Blind (p : ℕ) [Fact p.Prime] (n : ℕ) (f : Scalar I s K) :=
  ∀ i : I, ∀ h : ℕ, h < n → jet p (Finsupp.single (i,0) (p^h)) f = 0

variable [CharP K p]

lemma fall (h : Blind p (n+1) (f^p)) : Blind p n f := by
  intro i j hj
  have he := h i (j+1) (by omega)
  rw [pow_succ',← smul_eq_mul,← Finsupp.smul_single,coeff_step] at he
  exact eq_zero_of_pow_eq_zero he

lemma narrow (h : ∀ x ∈ (f^p).support, weight (wt p) x < p^(n+1)) :
    ∀ x ∈ f.support, weight (wt p) x < p^n := by
  intro x hx
  have hp := (Fact.out : Nat.Prime p).pos
  have ha : p • x ∈ (f^p).support := by
    rw [mem_support_iff,← map_frobenius_expand,coeff_map,coeff_expand_smul p hp.ne']
    exact pow_ne_zero _ (mem_support_iff.mp hx)
  specialize h _ ha
  rw [map_nsmul,smul_eq_mul,pow_succ'] at h
  exact lt_of_mul_lt_mul_left h hp.le

omit [CharP K p] in
lemma weight_zero (h : weight (wt p) x = 0) : x = 0 := by
  ext i
  by_contra he
  have h' : 0 < weight (wt p) x := by
    rw [Finsupp.weight_apply,Finsupp.sum]
    have hp := (Fact.out : Nat.Prime p).pos
    have hi : i ∈ x.support := Finsupp.mem_support_iff.mpr he
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,hi,by
      rw [smul_eq_mul]; exact Nat.mul_pos (Nat.pos_of_ne_zero he) (pow_pos hp _)⟩
  omega

variable [Infinite K] [PerfectRing K p] [Fintype I]

theorem constants (h : Blind p n f)
    (hd : ∀ x ∈ f.support, weight (wt p) x < p^n) : ∃ a : K, f = C a := by
  induction n generalizing f with
  | zero =>
    refine ⟨f.coeff 0,?_⟩
    ext x
    rw [coeff_C]
    split
    · rename_i hx; rw [hx]
    apply notMem_support_iff.mp
    intro hx
    have he := hd _ hx
    rw [pow_zero] at he
    exact absurd (weight_zero (by omega : weight (wt p) x = 0)).symm (by assumption)
  | succ n ih =>
    obtain ⟨g,rfl⟩ := root (p:=p) (f:=f)
      (fun i => by simpa [T] using h i 0 (Nat.succ_pos n))
    obtain ⟨a,rfl⟩ := ih (fall h) (narrow hd)
    exact ⟨a^p,(map_pow _ _ _).symm⟩

def lower (p : ℕ) [Fact p.Prime] (x : Expn I s) : Module.End K (Scalar I s K) where
  toFun := jet p x
  map_add' _ _ := jet_add _ _ _ _
  map_smul' c f := by
    rw [smul_eq_C_mul]
    simp only [jet,series,map_mul,run_C,RingHom.comp_apply,coeff_C_mul,RingHom.id_apply,
      smul_eq_C_mul]

omit [Fintype I] [CharP K p] [PerfectRing K p] in
open scoped IsMulCommutative in
lemma realizable (p : ℕ) [Fact p.Prime] (K I : Type) [Field K] [Infinite K] (s : ℕ) :
    ∃ ψ : Scalar I s K →ₐ[K] Module.End K (Scalar I s K),
      ∀ i : Slot I s, ψ (X i) = lower p (key p i) := by
  let φ := fun i : Slot I s => lower (K:=K) p (key p i)
  have hp : (Set.range φ).Pairwise Commute := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    apply LinearMap.ext
    exact jet_commute p _ _
  let R := Algebra.adjoin K (Set.range φ)
  let _ : IsMulCommutative R := Algebra.isMulCommutative_adjoin K hp
  let u : Slot I s → R := fun i => ⟨φ i,Algebra.subset_adjoin (Set.mem_range_self i)⟩
  refine ⟨R.val.comp (aeval u),fun i => ?_⟩
  rw [AlgHom.comp_apply,aeval_X]
  rfl

def action (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K] :
    Scalar I s K →ₐ[K] Module.End K (Scalar I s K) :=
  (realizable p K I s).choose

omit [Fintype I] [CharP K p] [PerfectRing K p] in
lemma operate (p : ℕ) [Fact p.Prime] (i : Slot I s) (f : Scalar I s K) :
    action p K (X i) f = jet p (key p i) f := by
  rw [action,(realizable p K I s).choose_spec i]
  rfl

omit [Fintype I] [CharP K p] [PerfectRing K p] in
lemma constant (p : ℕ) [Fact p.Prime] (a : K) (f : Scalar I s K) :
    action p K (C a) f = a • f := by
  rw [show action p K (C a) = algebraMap K (Module.End K (Scalar I s K)) a from
    (action p K).commutes a]
  rfl

def value (p : ℕ) [Fact p.Prime] (u f : Scalar I s K) : K := (action p K u f).coeff 0

lemma on_exponents {α : Type} {P : (α →₀ ℕ) → Prop} (x : α →₀ ℕ) (zero : P 0)
    (next : ∀ (x : α →₀ ℕ) i, P x → P (x + Finsupp.single i 1)) : P x := by
  induction x using Finsupp.induction₂ with
  | zero => exact zero
  | add_single i b x _ _ ih =>
    clear * - next x i b ih
    induction b with
    | zero => simpa
    | succ b hb =>
      rw [Finsupp.single_add,← add_assoc]
      exact next _ _ hb

omit [Fintype I] [CharP K p] [PerfectRing K p] in
lemma moves (p : ℕ) [Fact p.Prime] (x : Expn I s) (u f : Scalar I s K) :
    jet p x (action p K u f) = action p K u (jet p x f) := by
  induction u using MvPolynomial.induction_on generalizing f with
  | C c =>
    rw [constant,constant]
    exact (lower p x).map_smul c f
  | add u v hu hv => rw [map_add,LinearMap.add_apply,jet_add,hu,hv,LinearMap.add_apply]
  | mul_X u i ih =>
    rw [map_mul,Module.End.mul_apply,Module.End.mul_apply,operate,operate,ih,jet_commute]

omit [Fintype I] [CharP K p] [PerfectRing K p] in
lemma displace (p : ℕ) [Fact p.Prime] (z : Points I p s K) (u f : Scalar I s K) :
    shift z (action p K u f) = action p K u (shift z f) := by
  induction u using MvPolynomial.induction_on generalizing f with
  | C c => rw [constant,constant,smul_eq_C_mul,map_mul,shift_C,smul_eq_C_mul]
  | add u v hu hv => rw [map_add,LinearMap.add_apply,map_add,hu,hv,LinearMap.add_apply]
  | mul_X u i ih =>
    rw [map_mul,Module.End.mul_apply,Module.End.mul_apply,operate,operate,ih,shift_jet]

end
end DistributionBasis
