import CrossingProof.PacketRequest

/- Chapter 8. §8.7. For any fixed target position, only packets of lower index can send a request there. This removes the possibility of a cycle of requests without a header. -/
set_option autoImplicit false
set_option maxHeartbeats 1710000
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

open Multiset

abbrev depth (a : B.Place) := a.2.2.val

lemma increases {j i : B.Place} (h : j ∈ B.step i) : B.depth i < B.depth j := by
  unfold step request at h
  split at h
  · rw [Multiset.mem_singleton] at h
    subst j
    exact Nat.lt_succ_self _
  simp at h

def before (t : Multiset B.Place) (n : ℕ) := t.filter (fun r => B.depth r < n)

lemma reads_before (t : Multiset B.Place) (a : B.Place) :
    (B.asks (B.before t (B.depth a))).count a = (B.asks t).count a := by
  induction t using Multiset.induction_on with
  | empty => rfl
  | cons r t ih =>
    by_cases e : B.depth r < B.depth a
    · simp only [before,filter_cons,ite_eq_left e,singleton_add,asks,Slots.total_apply,map_cons,sum_cons,count_add] at ih ⊢
      rw [ih]
    have z : (B.step r).count a = 0 :=
      count_eq_zero.mpr fun h => e (B.increases h)
    simp only [before,filter_cons,ite_eq_right e,asks,Slots.total_apply,map_cons,sum_cons,count_add,
      z,zero_add] at ih ⊢
    exact ih

end SumProductProof.Second.Book

end

