import BoardMarkedWords

/- Deleting the tested position. In the unequal case all
remaining positions still form a single marked word. -/
set_option autoImplicit false
set_option maxHeartbeats 660000
namespace WordDeletion
noncomputable section
open Classical Ledger
open Real (log exp)

open Finset MarkedWords
variable {X K : Type} {m : ℕ} [CommMonoid K]

def drop (j : Fin (m+1)) (x : Fin (m+1) → X) := x ∘ j.succAbove

def restore (j : Fin (m+1)) (u : X) (x : Fin m → X) :=
  j.insertNth (α:=fun _ => X) u x

@[simp] lemma self (j : Fin (m+1)) (u : X) (x : Fin m → X) :
    restore j u x j = u := Fin.insertNth_apply_same ..

@[simp] lemma other (j : Fin (m+1)) (u : X) (x : Fin m → X) (r : Fin m) :
    restore j u x (j.succAbove r) = x r := Fin.insertNth_apply_succAbove ..

lemma positions (U C : X → K) (j : Fin m) (x : Fin m → X) :
    word U C m (j,x) = ∏ t, if t = j then C (x t) else U (x t) := by
  rw [← mul_prod_erase _ _ (mem_univ j),word,ite_eq_left rfl]
  exact congrArg _ (prod_congr rfl fun _ h => (ite_eq_right (mem_erase.mp h).1).symm)

lemma match_at (U C : X → K) (j : Fin (m+1)) (x : Fin (m+1) → X) :
    word U C (m+1) (j,x) = C (x j) * tpow U m (drop j x) := by
  rw [positions,Fin.prod_univ_succAbove _ j,tpow_apply,ite_eq_left rfl]
  exact congrArg _ (prod_congr rfl fun r _ => ite_eq_right (j.succAbove_ne r))

lemma miss (U C : X → K) (j : Fin (m+1)) (r : Fin m) (x : Fin (m+1) → X) :
    word U C (m+1) (j.succAbove r,x) = U (x j) * word U C m (r,drop j x) := by
  rw [positions,Fin.prod_univ_succAbove _ j,ite_eq_right (j.succAbove_ne r).symm,positions]
  simp only [drop,Function.comp_apply,Fin.succAbove_right_injective.eq_iff]

variable [NeZero m]
def smaller (j k : Fin (m+1)) : Fin m :=
  restore j 0 id k

@[simp] lemma smaller_other (j : Fin (m+1)) (r : Fin m) :
    smaller j (j.succAbove r) = r := other ..

lemma mismatch (U C : X → K) (j k : Fin (m+1)) (hk : k ≠ j) (x : Fin (m+1) → X) :
    word U C (m+1) (k,x) =
      U (x j) * word U C m (smaller j k,drop j x) := by
  obtain ⟨r,rfl⟩ := Fin.exists_succAbove_eq hk
  rw [smaller_other,miss]

end
end WordDeletion
