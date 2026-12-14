import JetBounds
import UniversalResidues

/- Invariant jets preserve divisibility after loss proportional to their weight. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace ResidueJets
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open Finsupp (weight)
open PivotChart UniversalResidues

variable {ι H Q K A B α : Type} [Field K] [CommRing A] [CommRing B]
variable {p s b n : ℕ} [Fact p.Prime] {f : Scalar ι s K}
variable {c : Chart ι H Q} [Fintype Q]

lemma specialize (h : Uniform c p b f) (φ : K →+* A)
    (v : Points ι p s A) (u : Points Q p s A) (g : W p (s+1) A) (y : Points H p s A) :
    g.coeff 0 ^ b ∣ run φ (fill c v u g y) f := by
  let w : Points (Params ι Q) p s A := Sum.elim (edit c v y) (fun j => j.elim g u)
  let L := change p (s+1) (run φ w)
  have hw (i) : L (col p s K i) = edit c v y i := change_run φ w (.inl i)
  have hu (j) : L (extra p s K (some j)) = u j := change_run φ w (.inr (some j))
  have hg : L (extra p s K none) = g := change_run φ w (.inr none)
  have hV : L ∘ col p s K = edit c v y := funext hw
  have hU : L ∘ (extra p s K ∘ some) = u := funext hu
  have ht : L ∘ whole c p s K = fill c v u g y := by
    rw [whole,map_fill,hV,hU,hg,← Function.comp_assoc L (col p s K) c.row,
      hV,edit,Function.extend_comp c.row.injective]
    funext k
    by_cases h : k ∈ Set.range c.row
    · obtain ⟨i,rfl⟩ := h
      change fill c (edit c v y) u g y (c.row i) = _
      simp only [fill,inside,linear,stable]
    change fill c (edit c v y) u g y k = _
    rw [fill,fill,untouched _ _ _ h,untouched _ _ _ h,untouched _ _ _ h]
  have hz : (extra p s K (ι := ι) (Q := Q) none).coeff 0 ^ b ∣
      run C (whole c p s K) f :=
    h _ _ _ _ _
  have hh := map_dvd (run φ w) hz
  have hc : (run φ w).comp C = φ := RingHom.ext (run_C φ w)
  rw [map_pow,run_nat,hc] at hh
  change (L (extra p s K none)).coeff 0 ^ b ∣ run φ (L ∘ whole c p s K) f at hh
  rwa [ht,hg] at hh

lemma fill_offset (v : ι → A) (u : Q → A) (g : A) (y : H → A) (z : ι → A)
    (t : A) :
    (fun i => g*t*z i + fill c v u g y i) =
      fill c (fun i => g*t*z i + v i) u g
        (fun i => y i + t*(z (c.row i) - linear c z u i)) := by
  funext k
  by_cases h : k ∈ Set.range c.row
  · obtain ⟨i,rfl⟩ := h
    have he : linear c (fun a => g*t*z a + v a) u i =
        g*t*linear c z u i + linear c v u i := by
      rw [linear,linear,linear,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j _ => by unfold entry; cases c.col i j <;> simp; ring
    rw [fill,fill,inside,inside,he]
    ring
  rw [fill,fill,untouched _ _ _ h,untouched _ _ _ h]

variable {w : α → ℕ}
def dilate (w : α → ℕ) (t : A) : MvPolynomial α A →+* MvPolynomial α A :=
  (aeval (fun i => C (t ^ w i) * X i)).toRingHom

lemma dilate_X (w : α → ℕ) (t : A) (i : α) :
    dilate w t (X i) = C (t ^ w i) * X i := aeval_X _ _

lemma dilate_monomial (w : α → ℕ) (t : A) (x : α →₀ ℕ) (a : A) :
    dilate w t (monomial x a) = C (t ^ weight w x) * monomial x a := by
  rw [monomial_eq]
  change aeval (fun i => C (t ^ w i) * X i) _ = _
  simp only [map_mul,aeval_C,algebraMap_eq,Finsupp.prod,map_prod,map_pow,aeval_X,
    mul_pow,prod_mul_distrib]
  have he : ∏ i ∈ x.support, ((C t : MvPolynomial α A) ^ w i) ^ x i =
      C t ^ weight w x := by
    simp only [← pow_mul,Finset.prod_pow_eq_pow_sum,Finsupp.weight_apply,Finsupp.sum,
      smul_eq_mul,mul_comm]
  rw [he]
  ring

lemma dilate_coeff (t : A) (f : MvPolynomial α A) (x : α →₀ ℕ) :
    (dilate w t f).coeff x = t ^ weight w x * f.coeff x := by
  conv_lhs => rw [← support_sum_monomial_coeff f,map_sum]
  rw [coeff_sum,sum_eq_single x]
  · rw [dilate_monomial,coeff_C_mul,coeff_monomial,ite_eq_left rfl]
  · intro i _ hi
    rw [dilate_monomial,coeff_C_mul,coeff_monomial,ite_eq_right hi,mul_zero]
  · exact fun h => by simp [notMem_support_iff.mp h]

omit [Fintype Q] in
lemma dilate_C (t : A) (a : A) : dilate w t (C a) = C a := by simp [dilate]

omit [Fintype Q] in
lemma dilate_series [CharP A p] (φ : K →+* A) (v : Points ι p s A)
    (f : Scalar ι s K) (t : A) :
    dilate (SlotCounts.wt p) t (series φ v f) =
      run (C.comp φ) (fun i => digit p (s+1) 0 (C t) * indets p s A i +
        change p (s+1) C (v i)) f := by
  let L := dilate (SlotCounts.wt p (ι := ι) (s := s)) t
  have hC : L.comp C = C := RingHom.ext (dilate_C t)
  have hX (i : ι) : change p (s+1) L (indets p s A i) =
      digit p (s+1) 0 (C t) * indets p s A i := by
    apply TruncatedWittVector.ext
    intro j
    rw [scale,← map_pow]
    exact dilate_X (SlotCounts.wt p) t (i,j)
  change L _ = _
  rw [series,run_nat]
  simp only [map_add,hX,change_comp,← RingHom.comp_assoc,hC]

lemma retained [CharP A p] (h : Uniform c p b f) (φ : K →+* A)
    (v : Points ι p s A) (u : Points Q p s A) (g : W p (s+1) A) (y : Points H p s A) :
    C (g.coeff 0 ^ b) ∣ dilate (SlotCounts.wt p) (g.coeff 0 ^ (s+1))
      (series φ (fill c v u g y) f) := by
  let L := change p (s+1) (C : A →+* MvPolynomial (Slot ι s) A)
  obtain ⟨t,ht⟩ := divisor (L g)
  rw [change_apply,← map_pow] at ht
  rw [dilate_series,ht]
  have he := fill_offset (c := c) (L ∘ v) (L ∘ u) (L g) (L ∘ y) (indets p s A) t
  rw [← map_fill] at he
  rw [show (fun i => L g*t*indets p s A i + change p (s+1) C (fill c v u g y i)) = _
    from he]
  rw [map_pow]
  exact specialize h (C.comp φ) _ _ (L g) _

lemma paid [CharP A p] (h : Uniform c p b f) (φ : K →+* A)
    (v : Points ι p s A) (u : Points Q p s A) (g : W p (s+1) A) (y : Points H p s A)
    (x : Expn ι s) :
    g.coeff 0 ^ b ∣ g.coeff 0 ^ ((s+1)*weight (SlotCounts.wt p) x) *
      run φ (fill c v u g y) (jet p x f) := by
  obtain ⟨P,hP⟩ := retained h φ v u g y
  refine ⟨P.coeff x,?_⟩
  rw [pow_mul,run_jet,← dilate_coeff,hP,coeff_C_mul]

variable [CharP K p]
lemma uniform_jet (h : Uniform c p b f) (x : Expn ι s)
    (hx : (s+1)*weight (SlotCounts.wt p) x + n ≤ b) : Uniform c p n (jet p x f) := by
  apply specialize_full
  let V := (col p s K : ι → WP p (s+1) (Slot (Params ι Q) s) K)
  let U := (extra p s K : Option Q → WP p (s+1) (Slot (Params ι Q) s) K)
  have hg := paid h C V (U ∘ some) (U none) (V ∘ c.row) x
  let X₀ := (X mark : RingOf ι Q s K)
  have hn : X₀ ≠ 0 := X_ne_zero _
  have hh := (pow_dvd_pow X₀ hx).trans hg
  rw [pow_add] at hh
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hn)).mp hh

omit [CharP K p] in
lemma uniform_pow (h : Uniform c p b f) (m : ℕ) : Uniform c p (b*m) (f^m) := by
  intro α v u g y
  rw [map_pow,pow_mul]
  exact pow_dvd_pow_of_dvd (h α v u g y) _

omit [CharP K p] in
lemma uniform_mono (h : Uniform c p b f) (hn : n ≤ b) : Uniform c p n f :=
  fun α v u g y => (pow_dvd_pow _ hn).trans (h α v u g y)

omit [Fintype Q] in
lemma jet_energy [Infinite K] {d : ℤ} (hf : Bound (en p) d f) (x : Expn ι s) :
    Bound (en p) (d - weight (en p) x) (jet p x f) := by
  let w : Slot ι s → ℤ := en p
  have h : Bound (Sum.elim w w) d (together p f) := by
    refine substitute hf (g := fun i => branch p s K Sum.inl i + branch p s K Sum.inr i) ?_
    intro i
    apply Gr.add _ _ zero_le_one
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inl (i,j))
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inr (i,j))
  rw [jet,← together_series]
  exact PairedVariables.pair_bound h x

omit [Fintype Q] [Fact p.Prime] [CharP K p] in
lemma energy_of_degree {d : ℤ} (hf : Bound (deg p) d f) : Bound (en p) (s*d) f := by
  refine (hf.scale (Nat.cast_nonneg s)).reweight ?_
  intro i
  simp only [en,deg,place,zero_mul,add_zero,one_mul,zero_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ i.2.isLt)
    (by positivity)
end
end ResidueJets
