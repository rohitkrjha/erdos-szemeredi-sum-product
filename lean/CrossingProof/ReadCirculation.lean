import CrossingProof.NeighborSlots
import CrossingProof.SurfaceCount

/- Chapter 8. §8.3. Translate between functions on ordered incidences and skew matrices on the names. Vertex flux is the row sum. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Map.Minor.Rows

variable {I : Type} {s : Finset I} (R : Rows s)

open Euler
variable [Fintype I]

def read : (R.D → ℚ) →ₗ[ℚ] I → I → ℚ where
  toFun x i j := ∑ d : R.D, if d.1 = i ∧ R.tip d = j then x d else 0
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp
  map_smul' c x := by
    funext i j
    simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp

lemma read_at (x) (d : R.D) : R.read x d.1 (R.tip d) = x d := by
  change (∑ a : R.D, if a.1 = d.1 ∧ R.tip a = R.tip d then x a else 0) = x d
  rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · simp
  exact fun a _ h => ite_eq_right fun e => h (R.unique e.1 e.2)

lemma skew (x) (h : ∀ d, x (R.rev d) = -x d) : Skew (R.read x) := by
  intro i j
  change (∑ d : R.D, if d.1 = j ∧ R.tip d = i then x d else 0) =
    -(∑ d : R.D, if d.1 = i ∧ R.tip d = j then x d else 0)
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv R.inv.toPerm _ _ fun d => ?_
  change _ = -(if (R.rev d).1 = i ∧ R.tip (R.rev d) = j then x (R.rev d) else 0)
  rw [R.rev_src,R.rev_tip,h]
  split_ifs <;> first | tauto | simp

lemma row (x) (a : flux R.src x = 0) (i : I) :
    ∑ j : Fin (R.l i).length, x ⟨i,j⟩ = 0 := by
  by_cases hi : i ∈ s
  · have eq := congrFun a ⟨i,hi⟩
    simp only [flux,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply] at eq
    rw [Fintype.sum_sigma,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at eq
    · simpa [src] using eq
    intro j _ h
    exact Finset.sum_eq_zero fun k _ => ite_eq_right fun e => h (congrArg Subtype.val e)
  have a : IsEmpty (Fin (R.l i).length) := ⟨fun j => hi (R.src ⟨i,j⟩).property⟩
  exact Finset.sum_eq_zero fun j _ => isEmptyElim j

lemma balanced (x) (a : flux R.src x = 0) : Balanced R.l (R.read x) := by
  intro i
  conv_lhs => rw [← List.ofFn_get (R.l i),List.map_ofFn,List.sum_ofFn]
  exact (Finset.sum_congr rfl fun j _ => R.read_at x ⟨i,j⟩).trans (R.row x a i)

end SumProductProof.Map.Minor.Rows

end

