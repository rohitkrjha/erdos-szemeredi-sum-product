import JetProjection
import IntegralExpressions
import ModularTests

/- One label at each height works simultaneously for arbitrarily large primes.
Each height may have its own finite set of admissible integer labels. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace LabelSelection
noncomputable section
open Classical Finset MvPolynomial WittTools WittGrading PivotEnergy WittEvaluation SignedWeights JetBounds
open SlotCounts (Slot Expn)
open Finsupp (weight)
open PivotChart UniversalResidues ResidueJets JetCutoff IntegralExpressions ScaledRows

variable {ι H Q K A α J I : Type} [Field K] {p s b T N : ℕ} [Fact p.Prime]

def Often (P : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K], Prop) :=
  ∀ n : ℕ, ∃ p : ℕ, n < p ∧ ∃ _ : Fact p.Prime, ∃ K : Type, ∃ _ : Field K,
    ∃ _ : CharP K p, ∃ _ : Infinite K, P p K

lemma Often.mono {P Q : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K], Prop}
    (h : Often P) (ht : ∀ (p : ℕ) [Fact p.Prime] (K : Type)
      [Field K] [CharP K p] [Infinite K], P p K → Q p K) : Often Q := by
  intro n
  obtain ⟨p,hp,hp',K,hK,hc,hi,h⟩ := h n
  exact ⟨p,hp,hp',K,hK,hc,hi,ht p K h⟩

lemma fixed_choice [Fintype I]
    (P : I → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Infinite K], Prop)
    (h : Often (fun p _ K _ _ _ => ∃ i, P i p K)) : ∃ i, Often (P i) := by
  by_contra! he
  unfold Often at he
  push Not at he
  choose n hn using he
  obtain ⟨p,hp,hp',K,hK,hc,hi,i,hi'⟩ := h (univ.sup n)
  exact hn i p (lt_of_le_of_lt (le_sup (mem_univ i)) hp) hp' K hK hc hi hi'

variable {Rows Slopes : J → Type} [∀ j, Fintype (Slopes j)]
variable (c : ∀ j, Chart ι (Rows j) (Slopes j))
variable [Fintype ι]

def Core (s T b : ℕ) (w : I → ι → ℤ) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] :=
  ∀ i, ∃ f : Scalar ι s K, Bound (deg p) ((3 * Fintype.card ι * (T*p^s):ℕ):ℤ) f ∧
    (∀ j, Uniform (c j) p (b*(T*p^s)) f) ∧
    run (RingHom.id K) (pointZ p s K (w i)) f ≠ 0

omit [Fintype ι] in
lemma base_cast (x : ι → ℤ) (i : ι) :
    (pointZ p s K x i).coeff 0 = (x i : K) := by
  rw [← base_apply,pointZ,map_intCast]

variable [CharP K p] [Infinite K]
lemma prepare {w : I → ι → ℤ} {f : Scalar ι s K}
    (hT : s+1 ≤ T) (hf : Bound (deg p) ((3 * Fintype.card ι * (T*p^s):ℕ):ℤ) f)
    (hu : ∀ j, Uniform (c j) p ((b+1)*(T*p^s)) f)
    (h : ∀ i, ¬ High (pointZ p s K (w i)) ((p:ℤ)^s) f) : Core c s T b w p K := by
  intro i
  obtain ⟨x,hx,hz⟩ := witness (h i)
  refine ⟨jet p x f,(jet_bound (p := p) 1 hf x).mono ?_,fun j => uniform_jet (hu j) x ?_,hz⟩
  · change _ - weight (deg p) x ≤ _
    rw [w_deg]
    exact sub_le_self _ (by positivity)
  rw [w_deg] at hx
  have he : weight (SlotCounts.wt p) x < p^s := by exact_mod_cast hx
  rw [add_mul b,one_mul,add_comm (b*_)]
  exact Nat.add_le_add_right (Nat.mul_le_mul hT he.le) _

omit [Infinite K] [CharP K p] in
lemma repeat_core {w : I → ι → ℤ} (h : Core c s T b w p K) (m : ℕ) :
    Core c s (T*m) b w p K := by
  intro i
  obtain ⟨f,hf,hu,hz⟩ := h i
  refine ⟨f^m,(hf.pow m).mono (le_of_eq (by push_cast; ring)),?_,
    by rw [map_pow]; exact pow_ne_zero _ hz⟩
  intro j
  rw [show b*(T*m*p^s) = b*(T*p^s)*m by ring]
  exact uniform_pow (hu j) m

omit [CharP K p] [Infinite K] in
theorem select [Fintype J] [∀ j, Fintype (Rows j)] [Nonempty ι]
    (hk : ∀ j, 8*(b+1)+16+(Fintype.card (Slopes j)+1) ≤ Fintype.card (Rows j)) :
    ∃ s T B : ℕ, 0 < s ∧ s+1 ≤ T ∧
      ∀ (I : Type) [Fintype I] (S : I → (ι → ℤ) → Prop),
        (∀ i, {x | S i x}.Finite) → (∀ i, Tests (S i) B) →
        ∃ w : I → ι → ℤ, (∀ i, S i (w i)) ∧ Often (fun p _ K _ _ _ => Core c s T b w p K) := by
  obtain ⟨s,T,hs,hT,haux⟩ := uniform_auxiliary c hk
  let B := JetProjection.cap (Fintype.card ι) s (3 * Fintype.card ι * T)
  refine ⟨s,T,B,hs,hT,?_⟩
  intro I hI S hfin ht
  let M (i : I) := {x // S i x}
  let (i : I) : Fintype (M i) := (hfin i).fintype
  let x (i : I) : M i → ι → ℤ := Subtype.val
  have he (i : I) : Tests (fun y => y ∈ Set.range (x i)) B := by
    intro f hf hz
    exact ht i f hf (fun a ha => hz a ⟨⟨a,ha⟩,rfl⟩)
  choose d hd using fun i => ModularTests.transfer (x i) (he i)
  let w (m : ∀ i, M i) := fun i => x i (m i)
  suffices h : Often (fun p _ K _ _ _ => ∃ m, Core c s T b (w m) p K) by
    obtain ⟨m,hm⟩ := fixed_choice (fun m p _ K _ _ _ => Core c s T b (w m) p K) h
    exact ⟨w m,fun i => (m i).property,hm⟩
  intro n
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (max n (max B (univ.sup d))+1)
  have hp0 := max_lt_iff.mp (Nat.lt_of_succ_le hp)
  obtain ⟨hB,hD⟩ := max_lt_iff.mp hp0.2
  let : Fact p.Prime := ⟨hp'⟩
  let K := AlgebraicClosure (ZMod p)
  refine ⟨p,hp0.1,inferInstance,K,inferInstance,inferInstance,inferInstance,?_⟩
  obtain ⟨f,hf,hg,hu⟩ := haux p K
  have hdeg : Bound (deg p) (((3 * Fintype.card ι * T:ℕ):ℤ)*(p:ℤ)^s) f := by
    apply hg.mono
    exact le_of_eq (by push_cast; ring)
  obtain ⟨F,hF,hdF,hvan⟩ := JetProjection.project hdeg hf hB
  have hx (i) : ∃ m : M i, ¬ High (pointZ p s K (x i m)) ((p:ℤ)^s) f := by
    by_contra! hn
    apply hF
    apply hd i p ((le_sup (mem_univ i)).trans_lt hD) K F hdF
    intro m
    simpa only [base_cast] using hvan _ (hn m)
  choose m hm using hx
  exact ⟨m,prepare c hT hg hu hm⟩
end
end LabelSelection
