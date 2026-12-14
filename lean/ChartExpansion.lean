import ConjugateOrder
import AuxiliaryVariable

/- Polynomials in the coordinates of the chart and their
pullbacks along the group action. -/
set_option autoImplicit false
set_option maxHeartbeats 1020000
namespace ChartExpansion
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights WittGrading FiniteGrading GroupGrading AuxiliaryVariable
open Finsupp (weight)

abbrev R (ι K : Type) [Field K] := MvPolynomial (Slot ι) K
abbrev S (ι K : Type) [Field K] := MvPolynomial (Slot ι ⊕ Unit) K
abbrev Ex (ι : Type) := Slot ι →₀ ℕ

variable {ι α β K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p]
  {g : GroupAt ι p (R ι K)} {d a : ℤ} {w : α → ℤ}

def pull (g : GroupAt ι p (Poly α K)) := aeval (R:=K) (project g)

def expand (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : G ι ℤ) :=
  pull (integral p (R ι K) g * chart p X)

def withVar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : G ι ℤ) (e : Option ι) :=
  pull (integral p (S ι K) g * move e (root ι p (axis _ _)) * chart p (side K))

def term (K : Type) [Field K] (v : α →₀ ℕ) : Poly α K := monomial v 1

omit [CharP K p] in
lemma pull_map (φ : Poly α K →+* Poly β K) (hc : ∀ a, φ (C a) = C a)
    (g : GroupAt ι p (Poly α K)) (f : R ι K) :
    φ (pull g f) = pull (act φ g) f := by
  have he : φ.comp (pull g).toRingHom = (pull (act φ g)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [pull,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
        aeval_C,algebraMap_eq,hc]
    intro i
    simp [pull,act_project]
  exact DFunLike.congr_fun he f

omit [CharP K p] in
lemma sub (b : G ι ℤ) (u : Slot ι → Poly α K)
    (f : R ι K) :
    aeval u (expand p K b f) = pull (integral p (Poly α K) b * chart p u) f := by
  let φ := (aeval (R:=K) u).toRingHom
  have hc (a : K) : φ (C a) = C a := aeval_C _ _
  rw [expand]
  change φ _ = _
  rw [pull_map φ hc,map_mul,integral_map,act_chart]
  rw [show φ ∘ X = u from funext (fun i => aeval_X _ _)]

lemma project_sub (g : G ι ℤ) (u : GroupAt ι p (Poly α K)) (f : R ι K) :
    aeval (project u) (expand p K g f) = pull (integral p (Poly α K) g * u) f := by
  rw [sub,pull,WittChart.replace]
  rfl

lemma degree_bound (g : GroupAt ι p (Poly α K)) (h : Wide w 1 1 g)
    {f : R ι K} (hf : Bound (deg p) d f) : Bound w d (pull g f) :=
  hf.substitute (h.normal le_rfl)

lemma expansion_degree (g : G ι ℤ) {f : R ι K} (hf : Bound (deg p) d f) :
    Bound (deg p) d (expand p K g f) :=
  degree_bound _ ((at_integer p K _ _).mul
    (chart_bound le_rfl (fun i => Bound.var (deg p) i)) le_rfl) hf

lemma line_degree (g : G ι ℤ) (e : Option ι) {f : R ι K} {D : ℕ} (hf : Bound (deg p) D f)
    (x : Ex ι) : (AuxiliaryVariable.read (withVar p K g e f) x).natDegree ≤ D := by
  apply AuxiliaryVariable.degree
  apply degree_bound _ _ hf
  refine Wide.mul (Wide.mul (at_integer p K _ _) (step e (Range.base _ _ ?_) 1) le_rfl)
    (chart_bound le_rfl ?_) le_rfl
  · exact Bound.var (plus (fun _ => 0) 1) (.inr ())
  intro i
  apply (Bound.var _ (Sum.inl i)).mono
  rcases i with j|⟨I,k⟩
  · exact zero_le_one
  change 0 ≤ (1+I.card*1)*(p:ℤ)^k.val
  positivity

def around (g : GroupAt ι p K) :=
  pull (act (C : K →+* R ι K) g * chart p X)

omit [CharP K p] in
lemma expand_as (g : G ι ℤ) : expand p K g = around (integral p K g) := by
  rw [around,integral_map]
  rfl

omit [CharP K p] in
lemma evaluate (g : G ι ℤ) (e : Option ι) (f : R ι K) (t : K) :
    atConst _ t (withVar p K g e f) =
      around (integral p K g * move e (root ι p t)) f := by
  rw [withVar,pull_map (atConst _ t) (at_C _ t),map_mul,map_mul,integral_map,act_move,act_chart,
    root,change_digit,at_axis,show atConst (Slot ι) t ∘ side K = X from funext (at_side t),
    around,map_mul,integral_map,act_move,root,change_digit]

def replacement (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (e : Option ι) (t : ℤ) :=
  project (bend (chart p (side K)) e t (axis (Slot ι) K))

lemma shifted (g : G ι ℤ) (e : Option ι) (f : R ι K) (t : ℤ) :
    shift _ (t:K) (withVar p K g e f) =
      aeval (replacement p K e t) (expand p K (g*move e t) f) := by
  have he : shift (Slot ι) (t:K) ∘ side K = side K := funext (shift_side _)
  rw [withVar,pull_map _ (fun v => shift_C _ v (t:K)),map_mul,map_mul,integral_map,act_move,
    act_chart,he,root,change_digit,shift_axis,replacement,project_sub,map_mul,integer_move]
  rw [map_intCast,pull,pull]
  exact congrArg (fun u => aeval u f)
    (perturb (integral p (S ι K) g) (chart p (side K)) e t (axis _ _))

def negative (p : ℕ) : Slot ι ⊕ Unit → ℤ := plus (fun i => -ord p i) (-1)

omit [DecidableEq ι] [Fintype ι] in
lemma order_pos (i : Slot ι) (p : ℕ) [Fact p.Prime] : 0 < ord p i := by
  rcases i with a|⟨I,j⟩
  · exact zero_lt_one
  have hp := (Fact.out : p.Prime).pos
  simp only [ord,GroupGrading.measure,Sum.elim_inr,mul_zero,add_zero,one_mul]
  positivity

lemma replacement_order (p : ℕ) [Fact p.Prime] [CharP K p] (e : Option ι) (t : ℤ) (i : Slot ι) :
    Bound (negative p) (-ord p i) (replacement p K e t i) := by
  apply ConjugateOrder.order_estimate
  apply ConjugateOrder.bent
  · exact Bound.var (negative p) (.inr ())
  · apply chart_bound (by decide)
    intro j
    have he : GroupGrading.measure p (-1) 0 j = -ord p j := by
      cases j <;> simp [ord,GroupGrading.measure]
    rw [he]
    exact Bound.var (negative p) (.inl j)
  rintro (j|j)
  · exact neg_nonpos.mpr (order_pos j p).le
  exact neg_nonpos.mpr zero_le_one

omit [CharP K p] in
lemma at_zero (g : G ι ℤ) (e : Option ι) (f : R ι K) (t : K) (x : Ex ι) :
    (Polynomial.taylor t (AuxiliaryVariable.read (withVar p K g e f) x)).coeff 0 =
    (around (integral p K g * move e (root ι p t)) f).coeff x := by
  rw [Polynomial.taylor_coeff_zero,← at_coeff,evaluate]

lemma high (e : Option ι) (t : ℤ) (x : Ex ι) (h : ℕ)
    {f : R ι K} (hf : Bound (fun i => -ord p i) a f)
    (hx : a < -(weight (ord p) x) - h) :
    (AuxiliaryVariable.read (aeval (replacement p K e t) f) x).coeff h = 0 := by
  by_contra hn
  have hb := hf.substitute (replacement_order p e t)
  have hl := read_bound (w:=fun i => -ord p i) (a:=-1) hb x hn
  have he : weight (fun i => -ord p i) x = -weight (ord p) x := by
    simpa using stat_mul (ord p) x (-1)
  rw [he,mul_neg_one] at hl
  omega

end
end ChartExpansion
