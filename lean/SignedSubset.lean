import Ledger

/- Signed incidence on consecutive levels of a finite Boolean lattice.
All coefficients are integers. Only the relative order of two distinct
labels determines the sign of an interchange. -/
set_option autoImplicit false
set_option maxHeartbeats 770000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Finset

abbrev Level (n k : ℕ) := {A : Finset (Fin n) // A.card = k}

namespace Incidence

variable {n k : ℕ} {i j : Fin n} {A B C : Finset (Fin n)}

def parity (i : Fin n) (A : Finset (Fin n)) : ℤ :=
  (-1) ^ (A.filter fun j => j < i).card

lemma parity_self (i : Fin n) (A : Finset (Fin n)) :
    parity i A * parity i A = 1 := by
  unfold parity
  rw [← mul_pow]
  simp

lemma parity_step (hj : j ∉ A) (i : Fin n) :
    parity i (insert j A) = (if j < i then -1 else 1) * parity i A := by
  unfold parity
  rw [filter_insert]
  split
  · have h : j ∉ A.filter (· < i) := fun e => hj (mem_filter.mp e).1
    rw [card_insert_of_notMem h,pow_succ,mul_comm]
  · simp

lemma parity_pair (h : i ≠ j) (hi : i ∉ C) (hj : j ∉ C) :
    parity i (insert j C) * parity j (insert i C) +
      parity j (insert j C) * parity i (insert i C) = 0 := by
  rw [parity_step hj,parity_step hi,parity_step hj,parity_step hi]
  rcases lt_or_gt_of_ne h with h|h
  · simp [h,not_lt.mpr h.le,mul_comm]
  · simp [h,not_lt.mpr h.le,mul_comm]

def upper (i j : Fin n) (A B : Finset (Fin n)) : Prop :=
  i ∉ A ∧ j ∉ B ∧ insert i A = insert j B

def lower (i j : Fin n) (A B : Finset (Fin n)) : Prop :=
  j ∈ A ∧ i ∈ B ∧ A.erase j = B.erase i

lemma upper_witness (h : i ≠ j) (u : upper i j A B) :
    ∃ C, i ∉ C ∧ j ∉ C ∧ A = insert j C ∧ B = insert i C := by
  obtain ⟨ha,hb,hu⟩ := u
  have hj : j ∈ A := (mem_insert.mp (hu.symm ▸ mem_insert_self j B)).resolve_left h.symm
  have hi : i ∈ B := (mem_insert.mp (hu ▸ mem_insert_self i A)).resolve_left h
  have he : A.erase j = B.erase i := by
    ext z
    by_cases s : z = i
    · simp [s,ha]
    by_cases t : z = j
    · simp [t,hb]
    have hz : z ∈ insert i A ↔ z ∈ insert j B := by rw [hu]
    simpa [s,t] using hz
  exact ⟨A.erase j,fun e => ha (mem_erase.mp e).2,notMem_erase _ _,
    (insert_erase hj).symm,by rw [he,insert_erase hi]⟩

lemma lower_witness (u : lower i j A B) :
    ∃ C, i ∉ C ∧ j ∉ C ∧ A = insert j C ∧ B = insert i C := by
  obtain ⟨hj,hi,he⟩ := u
  exact ⟨A.erase j,by rw [he];exact notMem_erase _ _,notMem_erase _ _,
    (insert_erase hj).symm,by rw [he,insert_erase hi]⟩


lemma self_upper (i : Fin n) (A B : Finset (Fin n)) :
    upper i i A B ↔ i ∉ A ∧ A = B := by
  constructor
  · rintro ⟨ha,hb,h⟩
    have e := congrArg (fun S : Finset (Fin n) => S.erase i) h
    exact ⟨ha,by simpa only [erase_insert ha,erase_insert hb] using e⟩
  rintro ⟨h,rfl⟩
  exact ⟨h,h,rfl⟩

lemma self_lower (i : Fin n) (A B : Finset (Fin n)) :
    lower i i A B ↔ i ∈ A ∧ A = B := by
  constructor
  · rintro ⟨ha,hb,h⟩
    have e := congrArg (fun S : Finset (Fin n) => insert i S) h
    exact ⟨ha,by simpa only [insert_erase ha,insert_erase hb] using e⟩
  rintro ⟨h,rfl⟩
  exact ⟨h,h,rfl⟩

theorem relation (i j : Fin n) (A B : Finset (Fin n)) :
    (if upper i j A B then parity i A * parity j B else 0) +
    (if lower i j A B then parity j A * parity i B else 0) =
    (if i = j then (1:ℤ) else 0) * (if A = B then 1 else 0) := by
  by_cases h : i = j
  · subst j
    rw [self_upper,self_lower]
    by_cases e : A = B
    · subst B
      by_cases ha : i ∈ A <;> simp [ha,parity_self]
    simp [e]
  by_cases u : upper i j A B ∨ lower i j A B
  · obtain ⟨C,hi,hj,rfl,rfl⟩ := u.elim (upper_witness h) lower_witness
    have hu : upper i j (insert j C) (insert i C) := by
      simp [upper,h,Ne.symm h,hi,hj,insert_comm]
    have hl : lower i j (insert j C) (insert i C) := by
      simp [lower,erase_insert hi,erase_insert hj]
    rw [ite_eq_left hu,ite_eq_left hl,ite_eq_right h,zero_mul]
    exact parity_pair h hi hj
  simp [not_or.mp u |>.1,not_or.mp u |>.2,h]

end Incidence


end
end Ledger
