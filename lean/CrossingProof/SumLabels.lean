import CrossingProof.TreeLabels
import CrossingProof.ListDistances

/- Chapter 8. §8.3. The unique sum labels check a total at every vertex. The label alphabet is polynomial in the size and contribution bound. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator.Parent

def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have bound : M*B+1 ≤ (M+B+2)^2 := by nlinarith
    exact row_card _ _ _ _ (by omega) (by omega) bound bound
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg w hw := by
    let _ := Fintype.ofFinite V
    have bound : ∑ u, w u ≤ M*B := by
      apply (Finset.sum_le_card_nsmul _ _ B (fun v _ => hw v)).trans
      rw [smul_eq_mul,Finset.card_univ,Fintype.card_eq_nat_card]
      exact Nat.mul_le_mul_right B hm
    obtain ⟨p,hp⟩ := exists_valid hm hg hr
    obtain ⟨s,t,force⟩ := totals hp w
    let label (v : V) : Row M (M*B) (M*B+1) :=
      (p v,⟨s v,Nat.lt_succ_of_le ((t.bound hp hr v).trans bound)⟩,⟨_,Nat.lt_succ_of_le bound⟩)
    refine ⟨label,fun v => ⟨⟨hp v,t v⟩,fun e => (t.root_val hp hr v e).symm,fun _ => rfl⟩,?_⟩
    intro c hc
    obtain ⟨a,b⟩ := checked (w:=w) c (fun v => (hc v).1)
    have eq := a.unique hp
    rw [eq] at b
    exact funext fun v => Prod.ext (congrFun eq v)
      (Prod.ext (Fin.ext (congrFun (force _ b) v)) (Fin.ext (count _ hr hc v)))
  sound _ _ hr _ c hc v := count c hr hc v

end SumProductProof.Separator.Parent

end

