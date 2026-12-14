import CrossingProof.ExactTable
import CrossingProof.PortFilter

/- Chapter 8. §8.2. Bounded graph replacement. The construction uses M = 12000K + 6, including room for both corrections. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof

open Filter Patch

theorem patch_of_crossing (cross : CrossingRule) : PatchRule := by
  intro K
  let M := 12000*K+6
  refine ⟨M,by omega,fun L H _ _ => ?_⟩
  filter_upwards [Polygon.straighten cross (5*K+3) K (L+H) (by omega),
    eventually_exp (2*M) 2 1 (by decide),eventually_ge_atTop 1] with w straight bound hw
  intro V _ h G r hr s hs leg inj free
  have hk := leg_bound h inj
  obtain ⟨P,hp,tab⟩ := initial h G r hr leg inj free
  have a := (straight s hs (by omega) P hp).count (Nat.div_le_self w 4)
  have slack : 12000*K*w+w+2 ≤ M*w := by unfold M;rw [add_mul];omega
  obtain ⟨J,_,p,hc,width,eq⟩ := a.exact_table hp hs hk slack
  let σ := (Fintype.equivFin J).symm
  refine ⟨_,fun k => (p (σ k)).filtered w,hc.trans ?_,fun k => (width (σ k)).filtered w,?_⟩
  · rw [Nat.div_one,mul_assoc] at bound
    calc
      _ ≤ 2^w+2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ,mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  intro x
  conv_lhs => rw [← mask_id w r leg hr]
  simp only [Piece.filtered,Piece.eval,check_ports]
  by_cases ok : Legal w x
  · simp only [ite_eq_left ok]
    obtain ⟨y,rfl⟩ := as_boundary w ok
    rw [← tab,eq]
    exact (σ.sum_comp fun i => (p i).term y).symm
  simp [ok]

end SumProductProof

end

