import GeometricReduction

/- Permuting and summing lists obtained by deleting a single slot. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}

namespace Omit
variable [Fintype J] (k : Fintype.card J = n+1)

def rest (k : Fintype.card J = n+1) (j : J) : Fin n ≃ {i : J // i ≠ j} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_subtype_compl (fun i => i = j),Fintype.card_subtype_eq,k]
    simp)

def slot (k : Fintype.card J = n+1) (j : J) (i : Fin n) : J := (rest k j i).val

def reorder (k : Fintype.card J = n+1) (j : J) (e : Equiv.Perm J) : Equiv.Perm (Fin n) :=
  (rest k j).trans ((e.subtypeEquiv (p:=fun i => i ≠ j) (q:=fun i => i ≠ e j)
    (fun _ => not_congr e.injective.eq_iff.symm)).trans (rest k (e j)).symm)

include k

lemma action (j : J) (e : Equiv.Perm J) (i : Fin n) :
    slot k (e j) (reorder k j e i) = e (slot k j i) := by
  simp [slot,reorder]

lemma save_one (f : J → ℝ) (j : J) :
    ∑ i, f (slot k j i) = (∑ i, f i) - f j := by
  have h := (rest k j).sum_comp (fun t => f t.val)
  rw [← Finset.sum_subtype (Finset.univ.erase j) (by simp : ∀ x, x ∈ Finset.univ.erase j ↔ x ≠ j)] at h
  exact h.trans (Finset.sum_erase_eq_sub (Finset.mem_univ j))

lemma total (f : J → ℝ) :
    ∑ j, ∑ i, f (slot k j i) = n * ∑ i, f i := by
  simp only [save_one k,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,k,
    nsmul_eq_mul,Nat.cast_succ]
  ring

lemma swaps (X : Type) (p : Tariff X) (x : J → X) (i j : J) :
    ∑ a, p.gap (x (slot k i a)) (x (Equiv.swap i j (slot k i a))) ≤ p.gap (x j) (x i) := by
  let f := fun z => p.gap (x z) (x (Equiv.swap i j z))
  have e := save_one k f i
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ _)] at e
  change (∑ a, f (slot k i a)) ≤ _
  rw [e]
  by_cases t : i = j
  · subst j
    simp [f]
  rw [Finset.sum_eq_single_of_mem j (by simp [Ne.symm t])]
  · simp [f]
  intro b hb h
  simp [f,Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hb).1 h]
end Omit


end
end Ledger
