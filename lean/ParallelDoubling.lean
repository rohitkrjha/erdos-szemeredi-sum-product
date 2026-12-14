import ParallelWires
import JoinWires
import TranslateSites

/- Doubling every displacement in a parallel family doubles the cost.
The remaining wires have exactly the same squared Euclidean norm. -/
set_option autoImplicit false
set_option maxHeartbeats 825000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {d : S} {U : Pack S} {H : Book S}

lemma Geometric.twice (hg : Geometric H) {s t : S} (ht : t-s = d)
    (J : Type) [Finite J] [Nonempty J] :
    H.cost s (t+d) J = 2*H.cost s t J := by
  have he : t+d-s = (2:ℝ) • (t-s) := by rw [two_smul,← ht]; abel
  rw [hg.segment,hg.segment,dist_comm s (t+d),dist_comm s t,dist_eq_norm,dist_eq_norm,
    he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]

lemma Parallel.double (hu : Parallel d U) (hg : Geometric H) :
    ∃ V : Pack S, Parallel (d+d) V ∧ weight V.x = weight U.x ∧ V.bill H = 2*U.bill H ∧
      (U.B.prod (U.B.shift d)).Res (tmul U.x U.x) V.B V.x := by
  induction hu with
  | unit s =>
    refine ⟨Pack.unit s,.unit s,rfl,by simp,?_⟩
    exact Board.takeAlong (f:=fun z => (z,z))
      (fun _ _ _ _ => ⟨fun _ => Subsingleton.elim ..,fun _ => Subsingleton.elim ..⟩)
      (fun _ => (one_mul (1:ℤ)).symm)
  | @line s t ht J _ _ =>
    have h1 : t+d-s = d+d := by rw [← ht]; abel
    refine ⟨Pack.line s (t+d) J,.line h1 J,rfl,hg.twice ht J,?_⟩
    have hh : s+d = t := by rw [← ht]; abel
    change ((Board.wire s t J).prod ((Board.wire s t J).shift d)).Res _ (Board.wire s (t+d) J) _
    rw [Board.shift_wire,hh]
    exact splice s t (t+d) J
  | @pair U V _ _ ih ik =>
    obtain ⟨U',hU,eU,cU,u⟩ := ih
    obtain ⟨V',hV,eV,cV,v⟩ := ik
    refine ⟨U'.pair V',.pair hU hV,?_,?_,?_⟩
    · change weight (tmul U'.x V'.x) = weight (tmul U.x V.x)
      rw [weight_tmul,weight_tmul,eU,eV]
    · rw [Pack.bill_pair,Pack.bill_pair,cU,cV,mul_add]
    exact (rearrange U.B V.B (U.B.shift d) (V.B.shift d) U.x V.x U.x V.x).trans (u.tmul v)


end
end Ledger
