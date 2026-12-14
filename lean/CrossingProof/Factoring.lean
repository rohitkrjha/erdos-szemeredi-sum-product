import CrossingProof.ClosedWords

/- Chapter 8. §8.3. A linear observable that vanishes on the kernel of the constraints can be written in terms of those constraints. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler

open LinearMap
variable {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

lemma through (A : V →ₗ[ℚ] W) (u : V →ₗ[ℚ] ℚ) (h : ∀ x, A x = 0 → u x = 0) :
    ∃ g : W →ₗ[ℚ] ℚ, ∀ x, u x = g (A x) := by
  have same {x y : V} (e : A x = A y) : u x = u y := by
    rw [← sub_eq_zero,← map_sub]
    exact h _ (by simp [e])
  choose rep hr using fun z : LinearMap.range A => z.property
  let r : LinearMap.range A →ₗ[ℚ] ℚ := {
    toFun z := u (rep z)
    map_add' x y := by
      rw [← map_add]
      apply same
      rw [hr,map_add,hr,hr]
      rfl
    map_smul' c x := by
      change u _ = c • u _
      rw [← map_smul]
      apply same
      rw [hr,map_smul,hr]
      rfl
  }
  obtain ⟨g,hg⟩ := r.exists_extend
  refine ⟨g,fun x => ?_⟩
  let w := A.rangeRestrict x
  change u x = (g.comp (LinearMap.range A).subtype) w
  rw [hg]
  exact same (hr w).symm

end SumProductProof.Map.Euler

end

