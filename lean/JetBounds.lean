import WittEvaluation

/- Invariant coefficients commute. Both signed degree bounds are sharp. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace JetBounds
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights
open SlotCounts (Slot Expn)
open Finsupp (weight)

variable {ι K : Type} {p s : ℕ} [Fact p.Prime] [Field K]
variable {f g : Scalar ι s K} {d e : ℤ}

abbrev Twin (ι : Type) (s : ℕ) := Slot ι s ⊕ Slot ι s

def branch (p s : ℕ) (K : Type) [Field K] (b : Slot ι s → Twin ι s) (i : ι) :
    WP p (s+1) (Twin ι s) K := TruncatedWittVector.mk p fun j => X (b (i,j))

def together (p : ℕ) [Fact p.Prime] (f : Scalar ι s K) :=
  run C (fun i => branch p s K Sum.inl i + branch p s K Sum.inr i) f

lemma together_series (p : ℕ) [Fact p.Prime] (f : Scalar ι s K) :
    sumAlgEquiv K (Slot ι s) (Slot ι s) (together p f) = series C (vars p (s+1) K) f := by
  let L := (sumAlgEquiv K (Slot ι s) (Slot ι s)).toAlgHom.toRingHom
  have hC : L.comp C = C.comp (C : K →+* Scalar ι s K) :=
    RingHom.ext fun a => PairedVariables.pair_C _
  have h₁ (i : ι) : change p (s+1) L (branch p s K Sum.inl i) = indets p s (Scalar ι s K) i := by
    apply TruncatedWittVector.ext
    exact fun j => sumAlgEquiv_X_inl K _ _ (i,j)
  have h₂ (i : ι) : change p (s+1) L (branch p s K Sum.inr i) =
      change p (s+1) C (vars p (s+1) K i) := by
    apply TruncatedWittVector.ext
    exact fun j => sumAlgEquiv_X_inr K _ _ (i,j)
  change L _ = _
  rw [together,run_nat,hC,series]
  simp only [map_add,h₁,h₂]

lemma together_swap (p : ℕ) [Fact p.Prime] (f : Scalar ι s K) :
    rename (Equiv.sumComm _ _) (together p f) = together p f := by
  let e := Equiv.sumComm (Slot ι s) (Slot ι s)
  let L := (rename (R := K) e).toRingHom
  have hC : L.comp C = C := RingHom.ext fun a => rename_C e a
  have h (b : Slot ι s → Twin ι s) (i : ι) :
      change p (s+1) L (branch p s K b i) = branch p s K (e ∘ b) i := by
    apply TruncatedWittVector.ext
    exact fun j => rename_X e (b (i,j))
  change L _ = _
  rw [together,run_nat,hC]
  simp only [map_add,h]
  apply congrArg (fun z : Points ι p s (MvPolynomial (Twin ι s) K) => run C z f)
  funext i
  exact add_comm (branch p s K Sum.inr i) (branch p s K Sum.inl i)

lemma jet_commute [Infinite K] (p : ℕ) [Fact p.Prime] (x y : Expn ι s) (f : Scalar ι s K) :
    jet p x (jet p y f) = jet p y (jet p x f) := by
  apply run_ext p
  intro z
  rw [at_jet,at_jet,shift_jet,shift_jet]
  have h := PairedVariables.pair_sym (together_swap p (shift z f)) y x
  rw [together_series] at h
  exact h

variable [CharP K p] [Infinite K]
lemma jet_bound (a : ℤ) {f : Scalar ι s K} (hf : Bound (place (fun _ => a) 0 p) d f)
    (x : Expn ι s) :
    Bound (place (fun _ => a) 0 p) (d - weight (place (fun _ => a) 0 p) x) (jet p x f) := by
  let w : Slot ι s → ℤ := place (fun _ => a) 0 p
  have h : Bound (Sum.elim w w) d (together p f) := by
    refine substitute hf (g := fun i => branch p s K Sum.inl i + branch p s K Sum.inr i) ?_
    intro i
    apply Gr.add _ _ le_rfl
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inl (i,j))
    · intro j
      exact Bound.var (Sum.elim w w) (Sum.inr (i,j))
  rw [jet,← together_series]
  exact PairedVariables.pair_bound h x

def low (p : ℕ) : Slot ι s → ℤ := place (fun _ => -1) 0 p

lemma low_eq (p : ℕ) (x : Expn ι s) : weight (low p) x = -weight (deg p) x := by
  have h : (low p : Slot ι s → ℤ) = fun i => (-1) * deg p i := by
    ext i
    simp [low,deg,place]
  rw [h,stat_mul,neg_one_mul]

def High (z : Points ι p s K) (d : ℤ) (f : Scalar ι s K) : Prop :=
  Bound (low p) (-d) (shift z f)

variable {z : Points ι p s K}

omit [CharP K p] [Infinite K] in
lemma high_iff : High z d f ↔ ∀ x ∈ (shift z f).support, d ≤ weight (deg p) x := by
  simp only [High,Bound,low_eq,neg_le_neg_iff]

omit [CharP K p] [Infinite K] in
lemma High.mono (h : High z d f) (he : e ≤ d) : High z e f :=
  Bound.mono h (neg_le_neg he)

omit [CharP K p] [Infinite K] in
lemma High.nonneg (z : Points ι p s K) (f : Scalar ι s K) : High z 0 f :=
  high_iff.mpr fun x _ => by rw [w_deg]; positivity

omit [CharP K p] [Infinite K] in
lemma High.sub (h : High z d f) (k : High z d g) : High z d (f-g) := by
  rw [High,map_sub]
  exact Bound.sub h k

omit [CharP K p] [Infinite K] in
lemma High.mul (h : High z d f) (k : High z e g) : High z (d+e) (f*g) := by
  rw [High,map_mul,neg_add]
  exact Bound.mul h k

omit [CharP K p] [Infinite K] in
lemma High.pow (h : High z d f) (n : ℕ) : High z (n*d) (f^n) := by
  rw [High,map_pow,← mul_neg]
  exact Bound.pow h n

lemma High.jet (h : High z d f) (x : Expn ι s) :
    High z (d - weight (deg p) x) (WittEvaluation.jet p x f) := by
  have ht := jet_bound (p := p) (-1) h x
  rw [High,shift_jet]
  change Bound (low p) (-d - weight (low p) x) _ at ht
  rw [low_eq] at ht
  exact ht.mono (by omega)

omit [CharP K p] [Infinite K] in
lemma High.vanish (h : High z d f) (hd : 0 < d) : run (RingHom.id K) z f = 0 := by
  rw [← shift_null]
  by_contra hc
  exact hd.not_ge (by simpa using high_iff.mp h 0 (mem_support_iff.mpr hc))

omit [CharP K p] [Infinite K] in
lemma witness (h : ¬ High z d f) :
    ∃ x, weight (deg p) x < d ∧ run (RingHom.id K) z (jet p x f) ≠ 0 := by
  rw [high_iff] at h
  push Not at h
  obtain ⟨x,hx,hd⟩ := h
  exact ⟨x,hd,by rw [at_jet]; exact mem_support_iff.mp hx⟩
end
end JetBounds
