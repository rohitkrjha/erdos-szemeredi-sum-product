import GridPlacement
import FinitePriceControl

/- Reference positions at any integer dilation. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth.Net
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}
variable {d : Net p T} {q : Tariff E} {R : ℝ} {a : ℕ}

def loc (d : Net p T) (j : ℕ) (x : Grid) := (j:ℝ)⁻¹ • d.F x

lemma loc_add (d : Net p T) (j : ℕ) (x y : Grid) : d.loc j (x+y) = d.loc j x + d.loc j y :=
  by simp [loc,smul_add]

lemma loc_norm (d : Net p T) (hj : 0 < j) (x : Grid) :
    (j:ℝ) * ‖d.loc j x‖ ≤ d.M * size x := by
  rw [loc,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),mul_inv_cancel_left₀ (by positivity)]
  exact d.lip _

lemma loc_dist (d : Net p T) (hj : 0 < j) (x y : Grid) :
    (j:ℝ) * dist (d.loc j x) (d.loc j y) = dist (d.F x) (d.F y) := by
  rw [loc,loc,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_inv_cancel_left₀ (by positivity),dist_eq_norm]

lemma zoom (d : Net p T) (hm : 0 < m) (x : Grid) :
    d.loc (a*m) (m • x) = (a:ℝ)⁻¹ • d.F x := by
  rw [loc,map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,Nat.cast_mul]
  congr 1
  field_simp

lemma cost_ref (hp : Least p) (d : Net p T) (ha : 0 < a) (hm : 0 < m) (x : Grid) (W : Pack E) :
    (a:ℝ) * (p.pull (fun i => d.loc (a*m) (x + m • d.v i))).cost W =
      (p.pull (d.F ∘ d.v)).cost W := by
  have f : (fun i => d.loc (a*m) (x + m • d.v i)) =
      fun i => (a:ℝ)⁻¹ • (d.F ∘ d.v) i + d.loc (a*m) x := by
    ext i
    rw [loc_add,zoom _ hm,add_comm]
    rfl
  rw [f,hp.metric.translate,hp.cost _ (by positivity : 0 < (a:ℝ)⁻¹),
    mul_inv_cancel_left₀ (by positivity)]


end
end Ledger.Smooth.Net
