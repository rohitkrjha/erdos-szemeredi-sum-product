import CrossingProof.ForwardOnly

/- Chapter 8. §8.7. Induction on the requested index determines all packet multiplicities from the headers. There is no way to omit or duplicate part of a chain. -/
set_option autoImplicit false
set_option maxHeartbeats 1710000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

lemma chain_unique {h : Multiset B.Stamp} {x y : Multiset B.Place}
    (a : B.Chained h x) (b : B.Chained h y) : x = y := by
  have aux (n : ℕ) : ∀ t : B.Place, B.depth t = n → x.count t = y.count t := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t e
      have early : B.before x (B.depth t) = B.before y (B.depth t) := by
        apply Multiset.ext.mpr
        intro j
        rw [before,before,count_filter,count_filter,e]
        split
        · rename_i l
          exact ih _ l j rfl
        rfl
      have eq : (B.asks x).count t = (B.asks y).count t := by
        rw [← B.reads_before x,← B.reads_before y,early]
      rw [← show B.calls h + B.asks x = x from a,
        ← show B.calls h + B.asks y = y from b,count_add,count_add,eq]
  exact Multiset.ext.mpr fun t => aux _ t rfl

lemma chain_iff (h : Multiset B.Stamp) (x : Multiset B.Place) :
    B.Chained h x ↔ x = B.paths h :=
  ⟨fun t => B.chain_unique t (B.full_chain h),fun e => e.symm ▸ B.full_chain h⟩

end SumProductProof.Second.Book

end

