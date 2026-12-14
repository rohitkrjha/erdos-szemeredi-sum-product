import CrossingProof.RotationNet

/- Chapter 8. §8.3. On a connected panel, the gradient and a single marked value determine a face potential uniquely. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

def circulation {x : Dart V → ℚ} (h : N.g.Flow N.boundary x) : LinearMap.ker N.balance :=
  ⟨⟨x,h.neg⟩,(N.balanced _).mp h⟩

variable [NeZero b]

def anchored : N.faces →ₗ[ℚ] LinearMap.ker N.balance × ℚ where
  toFun c := (N.circulation (N.flow c),c.val (N.t 0))
  map_add' a c := by
    refine Prod.ext (Subtype.ext (Subtype.ext (funext ?_))) rfl
    intro d
    change deriv (a.val + c.val) d = deriv a.val d + deriv c.val d
    simp only [deriv,Pi.add_apply]
    abel
  map_smul' r c := by
    refine Prod.ext (Subtype.ext (Subtype.ext (funext ?_))) rfl
    intro d
    change deriv (r • c.val) d = r • deriv c.val d
    simp [deriv,mul_sub]

lemma anchored_injective : Injective N.anchored := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have anchor : c.val (N.t 0) = 0 := congrArg Prod.snd hc
  have flat (d) : c.val (rot d) = c.val d :=
    sub_eq_zero.mp (congrArg (fun r => r.1.val.val d) hc)
  let f (v : V) := c.val (v,0)
  have same (d : Dart V) : c.val d = f d.1 :=
    cycle_induction (P:=fun i => c.val (d.1,i) = f d.1) rfl
      (fun i h => (flat (d.1,i)).trans h) d.2
  have compat (d : Dart V) : f d.1 = f (N.g.flip d).1 := by
    by_cases h : d ∈ N.boundary
    · rw [N.fixed_of_mem d h]
    rw [← same d,← same (N.g.flip d),← N.cross c h,flat]
  refine Subtype.ext (funext fun d => ?_)
  change c.val d = 0
  rw [← anchor,same d,same (N.t 0)]
  exact (N.conn _ _).const _ compat

end SumProductProof.Map.Euler.Net

end

