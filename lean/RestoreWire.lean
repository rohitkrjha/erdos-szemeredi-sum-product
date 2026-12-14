import LocalEndpoint
import BalancedMatrices

/- The two complementary contractions recover the original tensor
with its identity factor. This is an equality over the integers. -/
set_option autoImplicit false
set_option maxHeartbeats 845000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z : Type} [Fintype I] [Finite Z] {H : Book S}
    {p : ℕ} {ρ h d c : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b z : S} {D : Finset S}

namespace Balance
variable (M : Balance I d c)

def up (x : I × Z → ℤ) := spread x (gram M.plus)
def down (x : I × Z → ℤ) := spread x (turn (gram M.minus))

omit [Finite Z] in
lemma inverse (x : I × Z → ℤ) (i : I) (w : Z) (r s : M.R) :
    (M.up x + M.down x) (i,w,r,s) = x (i,w) * wire M.R ℤ (r,s) := by
  have hh (j : I) : gram M.plus i j r s + turn (gram M.minus) i j r s =
      (if i = j then (1:ℤ) else 0) * wire M.R ℤ (r,s) := by
    unfold gram turn
    rw [← M.joint]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp only [Pi.add_apply, up,down,spread,← Finset.sum_add_distrib,← mul_add,hh]
  simp [ite_mul,mul_ite]

lemma recover (hab : F a b)
    (hu : Tight H p ρ F (wired z a b I M.R C) (M.up x) (h+H.cost a b M.R))
    (hv : Tight H p ρ F (wired z a b I M.R C) (M.down x) (h+H.cost a b M.R))
    (hD : D.Nonempty) (hs : (wired z a b I M.R C).supp ⊆ D) (hr : Inside D F) :
    Tight H p ρ F (atSite z I C) x (h+H.toll D) := by
  apply Tight.drop hab M.R
  rw [add_right_comm h]
  exact (hu.add hv hD hs hr).pull (f:=fun y => (y.1.1,y.1.2,y.2))
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩) (fun u => (M.inverse x _ _ _ _).symm)

end Balance


end
end Ledger
