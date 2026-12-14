import IntegralTransfer
import BooleanLaplacian

/- At good primes, the integral Laplacian acts bijectively on
the closed forms in its layer. Its inverse, followed by contraction,
solves the simultaneous system of lowering equations. -/
set_option autoImplicit false
set_option maxHeartbeats 1060000
namespace BooleanPotential
noncomputable section
open Classical Finset SignSwitch BooleanOperators BooleanLaplacian IntegralTransfer

variable {I J K M : Type} [DecidableEq I] [Fintype I] [Fintype J] [Field K]
  [AddCommGroup M] [Module K M] {p d D : ℕ} {A : I → J → ℤ}

def test (A : I → J → ℤ) (d : ℕ) : Natural (J × Finset I) where
  act _ _ := AddMonoidHom.mk'
    (fun x => Function.uncurry (operator A d (Function.curry x))) (by
      intro x y
      exact congrArg Function.uncurry
        (BooleanLaplacian.add A d (Function.curry x) (Function.curry y)))
  maps φ x i := (operator_map A d (Function.curry x) φ i.1 i.2).symm

def threshold (A : I → J → ℤ) (D : ℕ) := (range (D+1)).sup (fun d => bound (test A d))

lemma injective [Nonempty I] (K : Type) [Field K] [Module K M] [CharP K p]
    (h : Design A) (hd : 100*d ≤ Fintype.card I)
    (hp : bound (test A d) < p) {y : Forms I J M} (hy : operator A d y = 0) :
    y = 0 := by
  have hr : ∀ v, (test A d).act ℝ v = 0 → v = 0 := by
    intro v hv
    have he : operator A d (Function.curry v) = 0 :=
      congrArg Function.curry hv
    exact congrArg Function.uncurry (kernel A d h hd _ he)
  have hu : (test A d).act M (Function.uncurry y) = 0 := congrArg Function.uncurry hy
  exact congrArg Function.curry (IntegralTransfer.inject _ hr K hp hu)

def scale (c : K) : M →+ M := AddMonoidHom.mk' (c • ·) (smul_add c)

def space (A : I → J → ℤ) (d : ℕ) (K M : Type) [Field K] [AddCommGroup M] [Module K M] :
    Submodule K (Forms I J M) where
  carrier := {y | Cycles A d y}
  zero_mem' := ⟨fun _ _ _ => rfl,fun _ _ => by simp⟩
  add_mem' {y z} h g := by
    constructor
    · intro j s hs
      exact (congrArg₂ (·+·) (h.1 j s hs) (g.1 j s hs)).trans (zero_add _)
    intro j k
    rw [Pi.add_apply,Pi.add_apply,map_add,map_add,h.2 j k,g.2 j k]
  smul_mem' c y h := by
    constructor
    · intro j s hs
      rw [Pi.smul_apply,Pi.smul_apply,h.1 j s hs,smul_zero]
    intro j k
    funext s
    exact (down_map A j (y k) s (scale c)).symm.trans
      ((congrArg (scale c) (congrFun (h.2 j k) s)).trans (down_map A k (y j) s (scale c)))

def change (A : I → J → ℤ) (d : ℕ) (K M : Type) [Field K] [AddCommGroup M] [Module K M] :
    space A d K M →ₗ[K] space A d K M where
  toFun y := ⟨operator A d y.val,preserves A d y.property⟩
  map_add' y z := Subtype.ext (BooleanLaplacian.add A d y.val z.val)
  map_smul' c y := by
    apply Subtype.ext
    funext j s
    exact (operator_map A d y.val (scale c) j s).symm

theorem potential [Nonempty I] (K : Type) [Field K] [Module K M] [FiniteDimensional K M]
    [CharP K p] (h : Design A) (hd : 100*D ≤ Fintype.card I)
    (hp : threshold A D < p) (hl : d ≤ D) {y : Forms I J M} (hy : Cycles A d y) :
    ∃ f : Finset I → M, Only (d+1) f ∧ ∀ j, down A j f = y j := by
  have hb : bound (test A d) < p :=
    lt_of_le_of_lt (le_sup (f:=fun a => bound (test A a)) (mem_range.mpr
      (Nat.lt_succ_of_le hl))) hp
  have hi : Function.Injective (change A d K M) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    exact Subtype.ext (injective K h ((Nat.mul_le_mul_left _ hl).trans hd)
      hb (congrArg Subtype.val hf))
  obtain ⟨z,hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
    hi ⟨y,hy⟩
  have he : operator A d z.val = y := congrArg Subtype.val hz
  exact ⟨contraction A z.val,supported A d z.property.1,
    fun j => (on_cycles A d z.property j).symm.trans (congrFun he j)⟩

end
end BooleanPotential
