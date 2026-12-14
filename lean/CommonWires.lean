import ParallelWires
import TranslateSites

/- Extract all wires with one chosen displacement, then take a common
product across primes. This never uses translation invariance of the
original finite set of permitted sites. -/
set_option autoImplicit false
set_option maxHeartbeats 825000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [NormedAddCommGroup S] [Finite X] {H : Book S} {B : Board S X}
    {x : X → ℤ} {p : ℕ} {ρ a : ℝ} {d : S} {D : Finset S} {P : Finset ℕ}

lemma Ride.peel_direction (h : Ride H p ρ (directed (insert d D)) B x a) :
    ∃ U : Pack S, Parallel d U ∧
      Ride H p ρ (directed D) (B.prod U.B) (tmul x U.x) (a+U.bill H) := by
  induction h with
  | plain hp =>
    exact ⟨Pack.unit d,.unit d,.plain (hp.product ((Pack.unit d).plain _ _ _))⟩
  | @drop _ _ _ _ a s t hr J _ _ _ ih =>
    obtain ⟨U,hu,hU⟩ := ih
    rcases Finset.mem_insert.mp hr with e|e
    · refine ⟨(Pack.line s t J).pair U,.pair (.line e J) hu,?_⟩
      rw [Pack.bill_pair,Pack.bill_line,← add_assoc]
      exact hU.pull (f:=fun z => ((z.1,z.2.1),z.2.2))
        (fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩) (fun _ => (mul_assoc ..).symm)
    refine ⟨U,hu,Ride.drop (s:=s) (t:=t) e J ?_⟩
    rw [add_right_comm a]
    refine hU.pull (f:=fun z => ((z.1.1,z.2),z.1.2))
      (fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩) ?_
    intro z
    simp only [tmul_apply]
    exact mul_right_comm ..


lemma Ride.common_direction (h : ∀ p ∈ P, Ride H p ρ (directed (insert d D)) B x a) :
    ∃ U : Pack S, Parallel d U ∧
      ∀ p ∈ P, Ride H p ρ (directed D) (B.prod U.B) (tmul x U.x) (a+U.bill H) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨Pack.unit d,.unit d,by simp⟩
  | @insert q P _ ih =>
    obtain ⟨U,hu,hU⟩ := (h q (Finset.mem_insert_self ..)).peel_direction
    obtain ⟨V,hv,hV⟩ := ih fun p hp => h p (Finset.mem_insert_of_mem hp)
    refine ⟨U.pair V,.pair hu hv,fun p hp => ?_⟩
    rw [Pack.bill_pair]
    rcases Finset.mem_insert.mp hp with rfl|hp
    · rw [← add_assoc]
      exact (hU.product (.plain (V.plain _ _ _))).pull
        (f:=fun z => ((z.1,z.2.1),z.2.2)) (fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
        (fun _ => (mul_assoc ..).symm)
    rw [add_comm (U.bill H),← add_assoc]
    refine ((hV p hp).product (.plain (U.plain _ _ _))).pull
      (f:=fun z => ((z.1,z.2.2),z.2.1)) (fun _ _ _ h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩) ?_
    intro z
    change x z.1 * (U.x z.2.1 * V.x z.2.2) = x z.1 * V.x z.2.2 * U.x z.2.1
    ring


end
end Ledger
