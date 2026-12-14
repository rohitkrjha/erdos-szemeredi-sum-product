import ChartTriangle
import SmoothSections

/- Coefficient tests have a distinguished common coordinate
projection. Their normalized sections have the same images. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace ChartSections
noncomputable section
open Classical Finset SubsetShift WittTools WittChart ChartMaps MvPolynomial
  SignedWeights GroupGrading ChartExpansion ChartTriangle
open Finsupp (weight)

variable {ι K : Type} [DecidableEq ι] [Fintype ι] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {B V U : Finset (Ex ι)}

def col (g : GroupAt ι p K) (V : Finset (Ex ι)) (x : Ex ι) :=
  fun v : ↥V => (around g (term K v.val)).coeff x

def projectTo (K : Type) [Field K] (h : B ⊆ V) : (↥V → K) →ₗ[K] (↥B → K) where
  toFun f i := f ⟨i,h i.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def raw (g : GroupAt ι p K) (B V : Finset (Ex ι)) : (↥B → K) →ₗ[K] (↥V → K) :=
  { toFun := fun b => ∑ x : ↥B, b x • col g V x
    map_add' := by intros; simp only [Pi.add_apply,add_smul,sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }

lemma vanish (g : GroupAt ι p K) (h : B ⊆ V) (b : ↥B → K)
    (he : projectTo K h (raw g B V b) = 0) : b = 0 := by
  apply _root_.funext
  refine minimal (fun (y x : ↥B) => (around g (term K x.val)).coeff y)
    (fun x => weight (deg p) x.val) ?_ b ?_
  · intro x y hh
    rw [triangular g x.val y.val hh]
    simp
  intro x
  have hh := congrFun he x
  change (∑ a : ↥B, b a • col g V a) ⟨x,h x.property⟩ = 0 at hh
  rw [Finset.sum_apply] at hh
  exact hh

lemma free (g : GroupAt ι p K) (h : B ⊆ V) :
    LinearIndependent K (fun x : ↥B => col g V x.val) := by
  rw [Fintype.linearIndependent_iff]
  intro b hb x
  have he : raw g B V b = 0 := hb
  exact congrFun (vanish g h b (by rw [he,map_zero])) x

lemma coordinates (g : GroupAt ι p K) (h : B ⊆ V) :
    Function.Bijective ((projectTo K h).comp (raw g B V)) := by
  have hi : Function.Injective ((projectTo K h).comp (raw g B V)) := by
    rw [injective_iff_map_eq_zero]
    exact vanish g h
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩

def coordinatesEquiv (g : GroupAt ι p K) (h : B ⊆ V) : (↥B → K) ≃ₗ[K] (↥B → K) :=
  LinearEquiv.ofBijective _ (coordinates g h)

def sectionAt (g : GroupAt ι p K) (h : B ⊆ V) :=
  (raw g B V).comp (coordinatesEquiv g h).symm.toLinearMap

def family (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (h : B ⊆ V) (g : G ι ℤ) := sectionAt (integral p K g) h

lemma sections (g : GroupAt ι p K) (h : B ⊆ V) : Function.LeftInverse (projectTo K h) (sectionAt g h) :=
  fun b => (coordinatesEquiv g h).apply_symm_apply b

lemma raw_inside (g : GroupAt ι p K) (h : B ⊆ V) (b : ↥B → K) :
    raw g B V b ∈ LinearMap.range (sectionAt g h) := by
  refine ⟨coordinatesEquiv g h b,?_⟩
  change raw g B V ((coordinatesEquiv g h).symm (coordinatesEquiv g h b)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma eval_formula (g : G ι ℤ) (h : B ⊆ V) (b : ↥B → K) (v : ↥V) :
    family p K h g b v = ∑ x : ↥B, (coordinatesEquiv (integral p K g) h).symm b x *
      (expand p K g (term K v.val)).coeff x.val := by
  rw [expand_as]
  change (∑ x : ↥B, (coordinatesEquiv (integral p K g) h).symm b x • col (integral p K g) V x) v = _
  rw [Finset.sum_apply]
  rfl

end
end ChartSections
