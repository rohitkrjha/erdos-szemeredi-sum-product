import CrossingProof.AreaTotals
import CrossingProof.Anchor

/- Chapter 8. §8.3. The prescribed terminal order makes internal areas cancel. A potential that realizes the first coordinate suffices. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable [NeZero b]
def Follows (c : Dart V → ℚ) := ∀ i, c (face N.g (N.t i)) = c (N.t (i+1))

variable [Fintype V]

lemma integrate_area (c : N.faces) (ord : N.Follows c.val) {x y : Dart V → ℚ}
    (hx : deriv c.val = x) (hy : N.g.Flow N.boundary y) :
    totalArea (pair x y) = area (N.boundary.map (pair x y)) := by
  subst x
  let z i := c.val (N.t i)
  have grad (i) : z (i+1) - z i = deriv c.val (N.t i) := by
    unfold z deriv
    rw [← ord i, face_apply, N.fixed]
  rw [N.inner_area _ _ c.val rfl hy,N.outer_area _ _ z grad hy]
  apply N.cancel (fun d => (2*c.val d+deriv c.val d)*y d)
  intro d hd
  have h : c.val (rot (N.g.flip d)) = c.val d := c.property d hd
  rw [deriv,deriv,h,N.cross c hd,hy.neg d hd]
  ring

lemma disk_of_surjective (onto : Surjective N.anchored) (ord : ∀ c : N.faces, N.Follows c.val) :
    N.g.Disk N.boundary := by
  intro u hu
  let x d := (u d).1
  let y d := (u d).2
  have a : N.g.Flow N.boundary x :=
    ⟨fun v => by unfold x; rw [← Prod.fst_sum,hu.sum]; rfl,
     fun d h => congrArg Prod.fst (hu.neg d h)⟩
  have b : N.g.Flow N.boundary y :=
    ⟨fun v => by unfold y; rw [← Prod.snd_sum,hu.sum]; rfl,
     fun d h => congrArg Prod.snd (hu.neg d h)⟩
  obtain ⟨c,h⟩ := onto (N.circulation a,0)
  exact N.integrate_area c (ord c) (x:=x) (congrArg (fun p => p.1.val.val) h) b

end SumProductProof.Map.Euler.Net

end

