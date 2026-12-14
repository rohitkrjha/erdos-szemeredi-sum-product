import CrossingProof.UsedKeys
import CrossingProof.Savings

/- Chapter 8. §8.6. The support and key-count bounds apply to every valid multiset, even when validity was inferred only from integer inequalities. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

variable {s : Scale} [s.Ample] {B : Library s} {M : ℕ}
    (P : Annotation B M (s.B shrinkBy) (s.B maxPart))

lemma small_rows (dim : Nat.card B.D ≤ s.B 1) : P.soup.SmallA := by
  have bound (x : s.Input) (m : Multiset P.Row) (valid : P.soup.Valid x m) :
      P.soup.sparsity m ≤ s.N * s.B (peak-gap) ∧
      ∀ k, (P.soup.group m k).card ≤ s.B maxPart := by
    have good := (P.correct x m).mp valid
    obtain ⟨t,Q,_,rfl⟩ := P.covered _ good
    have size : Nat.card (Sigma Q.V) ≤ capacity s :=
      (Multiset.card_tab (P.fill Q)).symm.le.trans valid.size
    have cut := P.cut Q
    have edges := crossing_count s ((cut.bound _ Q.sparse).trans
      (Nat.add_le_add size le_rfl))
    refine ⟨(P.sparse_count _ _ Q.connected (P.filled Q) good).trans (leftovers s edges dim),?_⟩
    intro k
    rw [Soup.group,Annotation.bag,Multiset.filter_tab,Multiset.card_tab]
    exact cut.small k
  exact ⟨le_rfl,fun x m h => (bound x m h).1,fun x m h => (bound x m h).2⟩

end SumProductProof.First

end

