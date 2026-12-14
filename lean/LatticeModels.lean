import LinearDeficits
import PriceHomogeneity
import BoundaryDrift

/- A plane admits arbitrarily fine additive lattice models. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C ε δ M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : Tariff E}
    {F : Grid →+ E} {v : E → Grid} {D : Finset (Pack E)} {T : Pack E}

def Fine (E : Type) [NormedAddCommGroup E] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (F : Grid →+ E) (v : E → Grid), ∀ a, dist (F (v a)) a ≤ ε

lemma rounded (a : ℝ) (hc : 0 < C) : ∃ z : ℤ, |(z:ℝ)*C-a| ≤ C := by
  refine ⟨⌊a/C⌋,?_⟩
  have u := (le_div_iff₀ hc).mp (Int.floor_le (a/C))
  have w := (div_lt_iff₀ hc).mp (Int.lt_floor_add_one (a/C))
  apply abs_le.mpr
  constructor <;> linarith

def frame (a b : E) : Grid →+ E where
  toFun x := (x.1:ℝ) • a + (x.2:ℝ) • b
  map_zero' := by simp
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,Int.cast_add,add_smul]; abel

lemma fine (d : Stage) : Fine d.E := by
  intro ε he
  let c := ε / (1 + ‖d.offset‖)
  have hc : 0 < c := by unfold c; positivity
  let F := frame (c • d.axis) (c • d.offset)
  suffices h : ∀ a, ∃ z, dist (F z) a ≤ ε by
    choose v hv using h
    exact ⟨F,v,hv⟩
  intro a
  obtain ⟨s,t,rfl⟩ := d.spans a
  obtain ⟨x,hx⟩ := rounded s hc
  obtain ⟨y,hy⟩ := rounded t hc
  refine ⟨(x,y),?_⟩
  have w : F (x,y) - (s • d.axis + t • d.offset) =
      ((x:ℝ)*c-s) • d.axis + ((y:ℝ)*c-t) • d.offset := by
    simp only [F,frame,AddMonoidHom.coe_mk,ZeroHom.coe_mk,smul_smul,sub_smul]
    abel
  rw [dist_eq_norm,w]
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,d.unit,mul_one]
  apply (add_le_add hx (mul_le_mul_of_nonneg_right hy (norm_nonneg _))).trans_eq
  rw [show c + c*‖d.offset‖ = c*(1 + ‖d.offset‖) by ring]
  exact div_mul_cancel₀ _ (by positivity : (1 + ‖d.offset‖) ≠ 0)


end
end Ledger.Smooth
