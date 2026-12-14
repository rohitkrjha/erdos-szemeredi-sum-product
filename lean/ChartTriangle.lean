import ChartExpansion

/- Scaling the constant center down to the identity shows that
the coefficient matrix is triangular on every set of monomials. -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace ChartTriangle
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights WittGrading FiniteGrading GroupGrading AuxiliaryVariable ChartExpansion
open Finsupp (weight)

variable {ι α K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p n : ℕ} [Fact p.Prime] [CharP K p]

def scale (α : Type) (d : ℕ) (x : W p n K) : W p n (MvPolynomial (α ⊕ Unit) K) :=
  TruncatedWittVector.mk p (fun i => C (x.coeff i) * axis α K ^ (d*p^i.val))

def variableCenter (g : GroupAt ι p K) : GroupAt ι p (S ι K) :=
  ⟨fun i => scale _ 1 (g.x i),fun I => scale _ (I.card+1) (g.z I)⟩

def grading (p : ℕ) : Slot ι ⊕ Unit → ℤ := plus (deg p) 1

omit [CharP K p] [Fact p.Prime] in
lemma bound {w : α → ℤ} (d : ℕ) (x : W p n K) :
    Range (plus w 1) d (scale α d x) := by
  rw [precise]
  intro i
  rw [scale,TruncatedWittVector.coeff_mk]
  have hh := (Bound.const (plus w 1) (x.coeff i)).mul
    ((Bound.var (plus w 1) (.inr ())).pow (d*p^i.val))
  simpa only [plus,Sum.elim_inr,mul_one,zero_add,Nat.cast_mul,Nat.cast_pow,axis] using hh

omit [CharP K p] [DecidableEq ι] in
lemma within (g : GroupAt ι p K) : Wide (grading p) 1 1 (variableCenter g) := by
  constructor
  · intro i
    exact (bound (w:=deg p) 1 (g.x i)).mono (by simp)
  intro I
  exact (bound (w:=deg p) (I.card+1) (g.z I)).mono (by simp)

omit [CharP K p] in
lemma origin (d : ℕ) (hd : 0 < d) (x : W p n K) :
    change p n (atConst α (0:K)) (scale α d x) = 0 := by
  apply TruncatedWittVector.ext
  intro i
  rw [change_apply,scale,TruncatedWittVector.coeff_mk,map_mul,map_pow,at_axis,map_zero,
    zero_pow (Nat.mul_pos hd (pow_pos (Fact.out : Nat.Prime p).pos _)).ne',mul_zero,
    TruncatedWittVector.coeff_zero]

omit [CharP K p] in
lemma endpoint (d : ℕ) (x : W p n K) :
    change p n (atConst α (1:K)) (scale α d x) = change p n C x := by
  apply TruncatedWittVector.ext
  intro i
  rw [change_apply,scale,TruncatedWittVector.coeff_mk,map_mul,map_pow,at_axis,map_one,
    one_pow,mul_one,at_C,change_apply]

omit [CharP K p] in
lemma start (g : GroupAt ι p K) :
    act (atConst _ (0:K)) (variableCenter g) = 1 := by
  apply G.ext
  · exact funext fun i => origin 1 (by decide) (g.x i)
  exact funext fun I => origin _ (Nat.succ_pos _) (g.z I)

omit [CharP K p] in
lemma finish (g : GroupAt ι p K) :
    act (atConst _ (1:K)) (variableCenter g) = act C g := by
  apply G.ext
  · exact funext fun i => endpoint 1 (g.x i)
  exact funext fun I => endpoint (I.card+1) (g.z I)

theorem triangular (g : GroupAt ι p K) (v x : Ex ι)
    (hw : weight (deg p) v ≤ weight (deg p) x) :
    (around g (term K v)).coeff x = if v = x then 1 else 0 := by
  let z := variableCenter g * chart p (side K)
  have hz : Wide (grading p) 1 1 z :=
    (within g).mul (chart_bound le_rfl (fun i => Bound.var (grading p) (.inl i))) le_rfl
  have he := highest (degree_bound z hz (atom (deg p) v 1)) hw 1 0
  have hs (a : K) : atConst (Slot ι) a ∘ side K = X := funext (at_side _)
  rw [pull_map _ (at_C _ 1),pull_map _ (at_C _ 0)] at he
  unfold z at he
  rw [map_mul,map_mul,finish,start,act_chart,act_chart,hs,hs,one_mul] at he
  unfold pull at he
  rw [project_chart] at he
  change (around g (term K v)).coeff x = _
  refine he.trans ?_
  rw [aeval_X_left]
  exact coeff_monomial _ _ _

lemma minimal {B : Type} [Fintype B] (v : B → B → K) (d : B → ℤ)
    (h : ∀ x y, d x ≤ d y → v y x = if x = y then 1 else 0)
    (w : B → K) (hw : ∀ x, ∑ y, w y * v y x = 0) :
    ∀ x, w x = 0 := by
  by_contra! hn
  let T := univ.filter (fun x => w x ≠ 0)
  have ht : T.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  obtain ⟨x,hx,hm⟩ := exists_min_image T d ht
  have he := hw x
  rw [sum_eq_single_of_mem x (mem_univ _),h x x le_rfl,ite_eq_left rfl,mul_one] at he
  · exact (mem_filter.mp hx).2 he
  intro y _ hy
  by_cases h₀ : w y = 0
  · rw [h₀,zero_mul]
  rw [h _ _ (hm y (mem_filter.mpr ⟨mem_univ _,h₀⟩)),ite_eq_right (Ne.symm hy),mul_zero]

end
end ChartTriangle
