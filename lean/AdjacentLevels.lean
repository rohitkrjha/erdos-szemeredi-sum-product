import SignedSubset

/- The two incidences are used with opposite orders on the two
indices. The shared middle level is a wire which will be discharged. -/
set_option autoImplicit false
set_option maxHeartbeats 825000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

namespace Incidence
variable {n k : ℕ}

def rise (i : Fin n) (A : Level n k) (C : Level n (k+1)) :=
  if i ∉ A.val ∧ insert i A.val = C.val then parity i A.val else 0

def fall (i : Fin n) (A : Level n k) (C : Level n (k-1)) :=
  if i ∈ A.val ∧ A.val.erase i = C.val then parity i A.val else 0

lemma higher (i j : Fin n) (A B : Level n k) :
    (∑ C, rise i A C * rise j B C) =
      if upper i j A.val B.val then parity i A.val * parity j B.val else 0 := by
  by_cases hi : i ∈ A.val
  · simp [rise,upper,hi]
  let T : Level n (k+1) :=
    ⟨insert i A.val, by rw [Finset.card_insert_of_notMem hi,A.property]⟩
  have h (C : Level n (k+1)) : rise i A C = if C = T then parity i A.val else 0 := by
    simp [rise,hi,Subtype.ext_iff,T,eq_comm]
  simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [rise,T,hi,upper,mul_ite,eq_comm]

lemma lower_sum (i j : Fin n) (A B : Level n k) :
    (∑ C, fall j A C * fall i B C) =
      if lower i j A.val B.val then parity j A.val * parity i B.val else 0 := by
  by_cases hj : j ∈ A.val
  · let T : Level n (k-1) :=
      ⟨A.val.erase j, by rw [Finset.card_erase_of_mem hj,A.property]⟩
    have h (C : Level n (k-1)) : fall j A C = if C = T then parity j A.val else 0 := by
      simp [fall,hj,Subtype.ext_iff,T,eq_comm]
    simp only [h,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    simp [fall,T,hj,lower,mul_ite,eq_comm]
  simp [fall,hj,lower]

theorem adjacent (i j : Fin n) (A B : Level n k) :
    (∑ C, rise i A C * rise j B C) + (∑ C, fall j A C * fall i B C) =
      (if i = j then (1:ℤ) else 0) * wire (Level n k) ℤ (A,B) := by
  rw [higher,lower_sum,relation]
  simp only [wire,Subtype.ext_iff]

end Incidence


end
end Ledger
