import CrossingProof.ArrayBoundary

/- Chapter 8. §8.6. Cell boundaries telescope vertically. The exterior word consists of the first b positions along the top, in increasing order. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

open Map
variable {n m b : ℕ} {h : b ≤ m+1}

def layer (u : Dart (Point n m) → Plane) (i : Fin (n+1)) (p : Port) :=
  lineArea (fun j => u ((i,j),p))

lemma total_row {u : Dart (Point n m) → Plane} (g : (network n m).Flow (rim h) u)
    (i : Fin (n+1)) :
    ∑ j, vertexArea u (i,j) = layer u i 0 - layer u i 2 := by
  have left := no_flux g ((i,0),3) (rim_out h _ (by decide)) (by simp)
  have last := no_flux g ((i,Fin.last m),1) (rim_out h _ (by decide)) (by simp)
  obtain ⟨bal,ar⟩ := row_formula
    (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
    (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
    (fun j => by simpa [Fin.sum_univ_four] using g.sum (i,j))
    (fun j => by simpa using g.neg ((i,j.castSucc),1) (rim_out h _ (by decide))) last
  rw [left,add_zero] at bal
  have cross {x y : Plane} (a : x+y=0) : wedge x y = 0 := by
    rw [eq_neg_of_add_eq_zero_left a]
    simp [wedge,mul_comm]
  rw [cross bal,add_zero] at ar
  exact ar

lemma disk_array (h : b ≤ m+1) : (network n m).Disk (rim h) := by
  intro u g
  have pair (i : Fin n) : layer u i.succ 0 = layer u i.castSucc 2 := by
    unfold layer
    rw [← opposite (fun j => u ((i.castSucc,j),2))]
    apply congrArg lineArea
    exact funext fun j => by simpa using g.neg ((i.castSucc,j),2) (rim_out h _ (by decide))
  have out : layer u (Fin.last n) 2 = 0 := by
    unfold layer
    rw [trim_top _ (Nat.zero_le _) (fun j _ => no_flux g _ (rim_out h _ (by decide)) (by simp))]
    simp [lineArea,area]
  rw [totalArea_eq,Fintype.sum_prod_type]
  simp_rw [total_row g]
  rw [Finset.sum_sub_distrib,Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => layer u i 2),out,add_zero]
  simp_rw [pair]
  rw [add_sub_cancel_right,rim,List.map_ofFn]
  apply trim_top (fun j => u ((0,j),0)) h
  intro j hj
  apply no_flux g _ _ (by simp)
  intro a
  obtain ⟨i,e⟩ := List.mem_ofFn.mp a
  have ei : Fin.castLE h i = j := congrArg (fun z => z.1.2) e
  subst j
  exact Nat.not_lt_of_ge hj i.isLt

end SumProductProof.First

end

