import TaylorProbes
import LabelSelection

/- Assemble a common Witt certificate for every degree parameter and target. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
namespace PatternProbes
noncomputable section
open Classical Finset MvPolynomial SignedWeights NestedBounds
open PivotEnergy JetBounds IntegralExpressions TwoTranslations BasePowers
open PivotChart UniversalResidues ResidueJets JetCutoff WittEvaluation WittGrading
open LabelSelection TaylorProbes

variable {α K β I ι : Type} [Field K] {s p T J E b a A n d : ℕ} [Fact p.Prime]
variable {Rows Slopes : β → Type} [∀ j, Fintype (Slopes j)]
variable {c : ∀ j, Chart ι (Rows j) (Slopes j)}

structure Code (α : Type) (c : ∀ j, Chart ι (Rows j) (Slopes j)) where
  V : ι → ZPoly α
  U : ∀ j, Slopes j → ZPoly α
  G : β → ZPoly α
  Y : ∀ j, Rows j → ZPoly α

structure ValidCode (C : Code α c) (a A : ℕ) : Prop where
  le : a ≤ A
  v : ∀ i, (C.V i).totalDegree ≤ a
  u : ∀ j k, (C.U j k).totalDegree ≤ A
  g : ∀ j, (C.G j).totalDegree ≤ A
  y : ∀ j k, (C.Y j k).totalDegree ≤ A

def ExactAt (C : Code α c) (x : α → ℤ) :=
  ∀ j, Fits (c j) C.V (C.U j) (C.G j) (C.Y j) x

def modulus (C : Code α c) (l : Option β) := l.elim 1 C.G

def expansion (a A : ℕ) (l : Option β) := l.elim a (fun _ => A+A)
def sizeG (A : ℕ) (l : Option β) := l.elim 0 (fun _ => A)
def length (a A d E J : ℕ) (l : Option β) :=
  J + (expansion a A l * d + (E+2*J) * sizeG A l)

def multipliers (C : Code α c) (E : ℕ) (l : Option β) := modulus C l ^ E

variable {C : Code α c} {x : I → α → ℤ}
omit [∀ j, Fintype (Slopes j)] in
lemma g_degree (h : ValidCode C a A) (l : Option β) :
    (modulus C l).totalDegree ≤ sizeG A l := by
  cases l with
  | none => simp [modulus,sizeG]
  | some j => exact h.g j

variable [CharP K p] [Infinite K]
lemma approximants (h : ValidCode C a A) {f : Scalar ι s K}
    (hf : Bound (deg p) ((d*p^s:ℕ):ℤ) f)
    (hu : ∀ j, Uniform (c j) p b f)
    (hr : (s+1)*(2*J*p^s) + (E+2*J)*p^s ≤ b) (l : Option β) :
    ∃ Φ : Scalar α s K,
      Bound (deg p) ((expansion a A l*d*p^s:ℕ):ℤ) Φ ∧
      Bound (en p) ((s*(d*p^s):ℕ):ℤ) Φ ∧
      (readW p s K (modulus C l)).coeff 0 ^ ((E+2*J)*p^s) ∣ Φ ∧
      ∀ x, ExactAt C x → High (pointZ p s K x) (((2*J*p^s:ℕ):ℤ)+1)
          (subst (readTuple p s K C.V) f - Φ) := by
  have hv (i : ι) : Valid a (readTuple p s K C.V i) := valid_read (h.v i)
  cases l with
  | none =>
    refine ⟨subst (readTuple p s K C.V) f,?_,?_,?_,?_⟩
    · apply (rescale hf (Nat.cast_nonneg a) (fun i => (hv i).degB)).mono
      simp [expansion,mul_assoc]
    · rw [Nat.cast_mul]
      exact substitute (energy_of_degree hf) (fun i => (hv i).enB)
    · rw [base_read]
      simp [modulus]
    intro x _
    rw [sub_self,High,map_zero]
    exact Bound.zero _ _
  | some j =>
    obtain ⟨Φ,hΦ,hg,hd,hx⟩ := pattern hf (hu j) hr
      (fun i => (h.v i).trans h.le) (h.u j) (h.g j) (h.y j)
    refine ⟨Φ,hΦ.mono ?_,hg.mono ?_,hd,fun x h => hx x (h j)⟩
    · simp [expansion,mul_assoc]
    simp only [Nat.cast_mul,le_refl]

variable [Fintype α]

lemma build (h : ValidCode C a A) {f : Scalar ι s K}
    (hf : Bound (deg p) ((d*p^s:ℕ):ℤ) f)
    (hu : ∀ j, Uniform (c j) p b f)
    (hr : (s+1)*(2*J*p^s) + (E+2*J)*p^s ≤ b) (l : Option β) :
    ∃ B : Pair α s K, Zdeg p (s*(d*p^s)+Fintype.card α*p^s+2*J*p^s) B ∧
      J+B.totalDegree ≤ length a A d E J l ∧
      ∀ z, ExactAt C z → Near p z (2*J*p^s+1)
        (MvPolynomial.C (subst (readTuple p s K C.V) f) - ordinary s K (multipliers C E l) * B) := by
  obtain ⟨Φ,hΦ,he,hd,hx⟩ := approximants h hf hu hr l
  obtain ⟨B,hB,ht,hg⟩ := BasePowers.separate hΦ he (g_degree h l) hd
  refine ⟨B,hB,Nat.add_le_add_left ht J,?_⟩
  intro z hz
  have hh := hx z hz
  have hn : Near p z (2*J*p^s+1)
      (MvPolynomial.C (subst (readTuple p s K C.V) f - Φ)) :=
    Near.scalar (by simpa only [Nat.cast_add,Nat.cast_one] using hh)
  rw [map_sub] at hn
  have ha := hn.add (hg z)
  rw [sub_add_sub_cancel] at ha
  rw [multipliers,map_pow]
  exact ha

omit [Fintype α] [Fact p.Prime] [CharP K p] [Infinite K] in
lemma price (hT : (s+1)*J ≤ T) :
    (s+1)*(2*J*p^s) + (b*T+2*J)*p^s ≤ (b+4)*(T*p^s) := by
  have hJ : J ≤ T := (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)).trans hT
  have he : (s+1)*(2*J) + (b*T+2*J) ≤ (b+4)*T := by linarith
  exact le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right (p^s) he).trans (le_of_eq (by ring)))

def width (m s : ℕ) := s*(3*m)+4

omit [Fintype α] [Fact p.Prime] [CharP K p] [Infinite K] in
lemma size_control {m f : ℕ} (hT : (s+1)*J ≤ T) (hf : f ≤ T) :
    J*p^s + (s*(3*m*T*p^s)+f*p^s+2*J*p^s) ≤ width m s * (T*p^s) := by
  have hJ : J ≤ T := (Nat.le_mul_of_pos_left _ (Nat.succ_pos s)).trans hT
  unfold width
  linarith [Nat.mul_le_mul_right (p^s) hJ,Nat.mul_le_mul_right (p^s) hf]

variable [Fintype ι] [Fintype β]
abbrev matrices (C : Code α c) (a A b J T : ℕ) (x : I → α → ℤ) :=
  fun (i : I) => probes (length a A (3*Fintype.card ι*T) (b*T) J) J (multipliers C (b*T)) (x i)

theorem from_core (h : ValidCode C a A)
    (hx : ∀ i, ExactAt C (x i)) (hT : (s+1)*J ≤ T) (hf : Fintype.card α ≤ T)
    (hc : Core c s T (b+4) (fun i => values C.V (x i)) p K) :
    Certified x (matrices C a A b J T x) s (J*p^s) (width (Fintype.card ι) s * (T*p^s)) p K := by
  let d := 3*Fintype.card ι*T
  refine Certified.mono (certify (W := s*(d*p^s)+Fintype.card α*p^s+2*J*p^s) ?_) le_rfl
    (size_control hT hf)
  intro t
  obtain ⟨f,hd,hu,hz⟩ := hc t
  rw [← mul_assoc] at hd
  choose B hB ht hg using build h hd hu (price hT)
  exact ⟨subst (readTuple p s K C.V) f,B,by rw [specialize_subst]; exact hz,hB,ht,
    fun i l => hg l _ (hx i)⟩

end
end PatternProbes
