import CrossingProof.RotationNet

/- Chapter 8. §8.3. Cancellation at internal ports and the two linear expressions for area. The boundary term is evaluated in the given terminal order. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Euler.Net

open Function Module
variable {V : Type} {b : ℕ} (N : Net V b)

variable [Fintype V]

lemma cancel (u : Dart V → ℚ) (h : ∀ d ∉ N.boundary, u (N.g.flip d) = -u d) :
    ∑ d, u d = ∑ i, u (N.t i) := by
  have eq : ∑ d, u (N.g.flip d) = ∑ d, u d := Equiv.sum_comp N.g.involutive.toPerm u
  have align : (∑ d ∈ N.boundary.toFinset, u d) = ∑ i, u (N.t i) := by
    rw [List.sum_toFinset _ N.nodup]
    simp [boundary,List.map_ofFn, List.sum_ofFn]
  have aux : ∑ d, (u d + u (N.g.flip d)) = ∑ d ∈ N.boundary.toFinset, (u d + u d) := by
    symm
    refine (Finset.sum_congr rfl (g:=fun d => u d + u (N.g.flip d)) ?_).trans
      (Finset.sum_subset (Finset.subset_univ _) ?_)
    · intro d hd
      rw [N.fixed_of_mem d (List.mem_toFinset.mp hd)]
    intro d _ hd
    rw [h d (mt List.mem_toFinset.mpr hd),add_neg_cancel]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,align,eq] at aux
  linarith

lemma boundary_sum {x : Dart V → ℚ} (h : N.g.Flow N.boundary x) : ∑ i, x (N.t i) = 0 := by
  rw [← N.cancel x h.neg, Fintype.sum_prod_type]
  simp [h.sum]

lemma inner_area (x y c : Dart V → ℚ) (hc : deriv c = x) (hy : N.g.Flow N.boundary y) :
    totalArea (pair x y) = dot (fun d => 2*c d+x d) y := by
  change _ = ∑ d, (2*c d+x d)*y d
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have k := area_formula (fun i => x (v,i)) _ (fun i => c (v,i))
    (fun i => congrFun hc (v,i)) (hy.sum v)
  simpa [vertexArea,Port,List.ofFn_succ,pair] using k

lemma outer_area [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (N.t i)) (hy : N.g.Flow N.boundary y) :
    area (N.boundary.map (pair x y)) = dot (fun i => 2*z i+x (N.t i)) (y ∘ N.t) := by
  rw [boundary,List.map_ofFn]
  exact area_formula _ _ _ hz (N.boundary_sum hy)

end SumProductProof.Map.Euler.Net

end

