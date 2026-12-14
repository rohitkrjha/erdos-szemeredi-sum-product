import CrossingProof.Quadrilateral
import CrossingProof.Bundles

/- Chapter 8. §8.2. Isolate two heavy crossing bundles of equal width, with exact cost and entry formulas. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Crossing
variable {N w s k : ℕ} {P : Polygon N w s}

abbrev All (P : Polygon N w s) := Joint w s P.Ω

structure Spot (P : Polygon N w s) (k : ℕ) where
  q : Quad N
  a : P.All.el → Label k
  b : P.All.el → Label k
  c : P.All.el → Label k
  d : P.All.el → Label k
  la : Local q.a a
  lb : Local q.b b
  lc : Local q.c c
  ld : Local q.d d
  core : Web N P.All
  ok : ∀ x, P.web.Ok x ↔ core.Ok x ∧ a x = c x ∧ b x = d x
  cost : ∀ f, P.web.cost f = core.cost f + k*q.cross f

lemma spot (h : ¬Noncrossing (P.web.Fat k)) : Nonempty (P.Spot k) := by
  unfold Noncrossing at h
  push Not at h
  obtain ⟨_,_,_,_,u,v,w,⟨e,rfl,rfl,he⟩,⟨r,rfl,rfl,hr⟩,_⟩ := h
  have ne : r ≠ e := fun t => u.ne (congrArg Edge.src t.symm)
  obtain ⟨a,c,U,la,lc,rem,eq,co⟩ := P.web.split he
  obtain ⟨b,d,V,lb,ld,_,eq',co'⟩ := U.split (hr.trans_eq (rem _ ne).symm)
  let q : Quad N := ⟨_,_,_,_,u,v,w,r.lt⟩
  refine ⟨⟨q,a,b,c,d,la,lb,lc,ld,V,?_,?_⟩⟩
  · intro x
    rw [eq,eq']
    tauto
  intro f
  rw [co,co']
  change _ = V.cost f + k*(f e+f r)
  rw [mul_add]
  ac_rfl

namespace Spot

variable (j : P.Spot k)

include j in
lemma floor : 2*k ≤ P.energy := by
  have a : 2 ≤ j.q.cross potential := (Nat.le_add_left ..).trans j.q.savings.1
  rw [energy,j.cost,mul_comm 2]
  exact (Nat.mul_le_mul_left _ a).trans (Nat.le_add_left ..)

def kernel (z : P.All.el) : ℤ := if j.core.Ok z then P.g z else 0
def test (z : P.All.el) : ℤ := if j.a z = j.c z ∧ j.b z = j.d z then 1 else 0

lemma eval_test (x : Bdy w s) : P.eval x = ∑ y : P.Ω.el, j.kernel (x,y)*j.test (x,y) := by
  unfold eval
  apply Finset.sum_congr rfl
  intro y _
  simp only [kernel,test,mul_ite,mul_one,mul_zero,← ite_and]
  exact if_congr ((j.ok _).trans and_comm) rfl rfl

def resolved (t : Term k) (z : P.All.el) := t.contract (j.a z) (j.b z) (j.c z) (j.d z)

end Spot

end SumProductProof.Patch.Polygon

end

