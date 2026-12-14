import CrossingProof.SupportUnion
import CrossingProof.RootLedger

/- Chapter 8. §8.6. Assigning a row to just one key cannot increase the sum of the sizes of the supports. A port balance can be analyzed on the original vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

variable {X A K V : Type} [Finite A] [Fintype K]
lemma split_support (m : Multiset X) (key : X → K) (u : X → A → ℤ) :
    (∑ k, supportSize (((m.filter (fun r => key r = k)).map u).sum)) ≤
      (m.map (fun r => supportSize (u r))).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons r m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons]
    apply le_trans _ (Nat.add_le_add_left ih (supportSize (u r)))
    have mark : supportSize (u r) = ∑ k, if key r = k then supportSize (u r) else 0 := by simp
    conv_rhs => lhs; rw [mark]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases h : key r = k
    · simpa [h] using supportSize_add (u r) (((m.filter (fun r => key r = k)).map u).sum)
    simp [h]

omit [Finite A] in
lemma sum_selected [Fintype V] (f : V → X) (p : X → Prop) [DecidablePred p] (u : X → A → ℤ) :
    (((Multiset.tab f).filter p).map u).sum = ∑ v, if p (f v) then u (f v) else 0 := by
  rw [← First.Library.sum_pick,Multiset.map_tab,Multiset.sum_tab]

end SumProductProof

end

