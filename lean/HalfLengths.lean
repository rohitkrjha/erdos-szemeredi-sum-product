import TranslateSites
import ClosedBounds

/- Midpoint distances and the exact prices of the two half segments. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {H : Book S}

def center (a b : S) := (2:ℝ)⁻¹ • a + (2:ℝ)⁻¹ • b

lemma center_symm (a b : S) : center a b = center b a := add_comm _ _

@[simp] lemma center_same (a : S) : center a a = a := by
  rw [center,← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num,one_smul]

lemma center_left (a b : S) : dist a (center a b) = dist a b / 2 := by
  have h : a - center a b = (2:ℝ)⁻¹ • (a-b) := by
    unfold center
    module
  rw [dist_eq_norm,dist_eq_norm,h,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  ring

lemma center_right (a b : S) : dist (center a b) b = dist a b / 2 := by
  rw [dist_comm,center_symm,center_left,dist_comm]

variable {J : Type} [Finite J] [Nonempty J]

omit [NormedSpace ℝ S] in
lemma Geometric.self (hg : Geometric H) (s : S) (J : Type) [Finite J] [Nonempty J] :
    H.cost s s J = 0 := by rw [hg.segment,dist_self,zero_mul]

omit [NormedSpace ℝ S] in
lemma Geometric.reverse (hg : Geometric H) (s t : S) (J : Type) [Finite J] [Nonempty J] :
    H.cost t s J = H.cost s t J := by rw [hg.segment,hg.segment,dist_comm]

lemma Geometric.first (hg : Geometric H) (a b : S) (J : Type) [Finite J] [Nonempty J] :
    H.cost a (center a b) J = H.cost a b J / 2 := by
  rw [hg.segment,hg.segment,center_left]
  ring

lemma Geometric.second (hg : Geometric H) (a b : S) (J : Type) [Finite J] [Nonempty J] :
    H.cost (center a b) b J = H.cost a b J / 2 := by
  rw [hg.segment,hg.segment,center_right]
  ring


end
end Ledger
