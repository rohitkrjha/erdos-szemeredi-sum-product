import CrossingProof.BoundedRows
import CrossingProof.Sockets

/- Chapter 8. §8.6. An ordered port color contributes +1 to its own coordinate and −1 to the reverse. Testing every coordinate against zero forces exact equality of the two multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Classical
namespace SumProductProof.First

variable {A X : Type}

def pairCharge (u v : A) : A → ℤ := postAt u 1 + postAt v (-1)
def portCharge (F : X → Port → Socket A) (x : X) :=
  ∑ i, pairCharge (F x i) (F x i).swap

lemma units_count [DecidableEq A] (m : Multiset A) (a : A) :
    (m.map (postAt · 1)).sum a = m.count a := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons v m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,Multiset.count_cons,ih]
    by_cases e : a = v <;> simp [postAt,e,add_comm]

lemma pairs_count [DecidableEq A] (m : Multiset (Socket A)) (a : Socket A) :
    (m.map (fun u => pairCharge u u.swap)).sum a =
      (m.count a : ℤ) - m.count a.swap := by
  have neg : (fun u : Socket A => postAt u.swap (-1)) = (fun u => -(postAt u.swap 1)) := by
    funext u r
    by_cases e : r = u.swap <;> simp [postAt,e]
  unfold pairCharge
  rw [Multiset.sum_map_add,neg,Pi.add_apply,units_count,Multiset.sum_map_neg,Pi.neg_apply]
  have h : ((m.map Prod.swap).map (postAt · 1)).sum a = (m.count a.swap : ℤ) := by
    rw [units_count]
    have k : (m.map Prod.swap).count a = m.count a.swap := by
      simpa using Multiset.count_map_eq_count' Prod.swap m Prod.swap_injective a.swap
    exact congrArg Nat.cast k
  rw [Multiset.map_map] at h
  exact congrArg (fun z : ℤ => m.count a + -z) h

lemma ports_total (F : X → Port → Socket A) (m : Multiset X) :
    (m.map (portCharge F)).sum = ((sockets F m).map (fun u => pairCharge u u.swap)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [sockets]
  | cons v m ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,ih]
    unfold sockets
    rw [Multiset.cons_bind,Multiset.map_add,Multiset.sum_add,Multiset.map_tab,Multiset.sum_tab]
    rfl

lemma ports_iff (F : X → Port → Socket A) (m : Multiset X) :
    (∀ a, (m.map (portCharge F)).sum a ≤ 0) ↔ Bal F m := by
  rw [ports_total,Bal,inBal_count]
  simp_rw [pairs_count,sub_nonpos,Int.ofNat_le]
  exact ⟨fun h a => le_antisymm (by simpa using h a.swap) (h a),
    fun h a => (h a).symm.le⟩

end SumProductProof.First

end

