import BoardCoordinates
import CoordinateTravel
import JointInterpolation

/- Joint convexity on any finite board without assumptions on its presentation. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)


variable {S R : Type} (τ : Tariff S) {f g z : R → S}

lemma by_steps [Nonempty R] (W : Pack R) (h : ∀ i, StepAlong τ (f i) (g i) (z i)) :
    (τ.pull z).cost W ≤ ((τ.pull f).cost W + (τ.pull g).cost W)/2 := by
  let T := insert (Classical.arbitrary R) W.B.finite_supp.toFinset
  let e := Fintype.equivFin ↥T
  let u : Fin (Fintype.card ↥T) → R := fun i => (e.symm i).val
  let : Nonempty (Fin (Fintype.card ↥T)) :=
    ⟨e ⟨_,Finset.mem_insert_self ..⟩⟩
  have k : W.B.supp ⊆ Set.range u := by
    intro r hr
    have rt : r ∈ T := Finset.mem_insert_of_mem (W.B.finite_supp.mem_toFinset.mpr hr)
    exact ⟨e ⟨r,rt⟩,by simp [u]⟩
  obtain ⟨v,_,w⟩ := express (S:=S) k
  obtain ⟨D,hD,t⟩ := Travel.exists (X:=W.X) (u:=f ∘ u) (v:=g ∘ u) (w:=z ∘ u)
    (τ:=τ) (fun i => h (u i))
  have b := τ.midway 1 0 D _ t (Tight.initial (w τ f).le) (Tight.initial (w τ g).le)
  have l := b.no_rate hD t.support.2.2
  rwa [w,WithBot.coe_le_coe] at l

lemma cost_mid [Nonempty R] (W : Pack R) (h : ∀ i, τ.Mid (f i) (g i) (z i)) :
    (τ.pull z).cost W ≤ ((τ.pull f).cost W + (τ.pull g).cost W)/2 := by
  let fix (k : R → S) (i : R) := if 0 < τ.gap (f i) (g i) then k i else f i
  have hz : ∀ i, StepAlong τ (f i) (fix g i) (fix z i) := by
    intro i
    by_cases e : 0 < τ.gap (f i) (g i)
    · simp only [fix,e,ite_true]
      exact Or.inr ⟨h i,e⟩
    simp only [fix,e,ite_false]
    exact Or.inl ⟨rfl,rfl⟩
  have l (i : R) : τ.gap (fix g i) (g i) = 0 ∧ τ.gap (fix z i) (z i) = 0 := by
    by_cases e : 0 < τ.gap (f i) (g i)
    · simp [fix,e]
    have r := le_antisymm (le_of_not_gt e) (τ.gap_pos _ _)
    simp [fix,r,(h i).1]
  rw [τ.zero_moves W (fun i _ => (l i).2),τ.zero_moves W (fun i _ => (l i).1)]
  exact τ.by_steps W hz

end
end Ledger.Tariff
