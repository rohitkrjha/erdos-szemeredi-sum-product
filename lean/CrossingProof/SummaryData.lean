import CrossingProof.FirstCompression
import CrossingProof.SortedSlots

/- Chapter 8. §8.7. A canonical sparse vector has a strictly increasing coordinate list and no zero entries. Its order is fixed once, before any grouping. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Second

variable {C : Type} {m n : ℕ}
abbrev Vector (C : Type) (n m : ℕ) := Fin m → C × Codec.Signed n

def read (v : Vector C n m) : C → ℤ := ∑ i, postAt (v i).1 (v i).2.val
def Canonical [LinearOrder C] (v : Vector C n m) :=
  StrictMono (fun i => (v i).1) ∧ ∀ i, (v i).2.val ≠ 0

lemma read_at {v : Vector C n m} (h : Function.Injective (fun i => (v i).1)) (i) :
    read v (v i).1 = (v i).2.val := by
  rw [read,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [postAt]
  intro j _ e
  exact ite_eq_right (fun a => e (h a.symm))

lemma read_off (v : Vector C n m) {c : C} (h : ∀ i, c ≠ (v i).1) : read v c = 0 := by
  rw [read,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (h i)

variable [LinearOrder C] {v : Vector C n m}
lemma Canonical.support (h : Canonical v) (c) :
    read v c ≠ 0 ↔ ∃ i, (v i).1 = c := by
  constructor
  · intro a
    by_contra! b
    exact a (read_off v (fun i => (b i).symm))
  rintro ⟨i,rfl⟩
  rw [read_at h.1.injective]
  exact h.2 i

def Canonical.enumerate (h : Canonical v) : Fin m ≃o {c // read v c ≠ 0} :=
  let f (i : Fin m) := (⟨(v i).1,(h.support _).mpr ⟨i,rfl⟩⟩ : {c // read v c ≠ 0})
  have inc : StrictMono f := fun _ _ e => h.1 e
  have onto : Function.Surjective f := by
    rintro ⟨c,b⟩
    obtain ⟨i,rfl⟩ := (h.support c).mp b
    exact ⟨i,rfl⟩
  { toEquiv := Equiv.ofBijective f ⟨inc.injective,onto⟩
    map_rel_iff' := inc.le_iff_le }

lemma Canonical.size (h : Canonical v) : supportSize (read v) = m :=
  (Nat.card_congr h.enumerate.symm.toEquiv).trans (Nat.card_fin _)

end SumProductProof.Second

end

