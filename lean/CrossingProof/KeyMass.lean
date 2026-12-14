import CrossingProof.SignedRows

/- Chapter 8. §8.6. Count one unit for each active key plus the support of its total row charge. External postings do not enter this support. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

abbrev shrinkBy := gap + 100000
abbrev maxPart := shrinkBy * 1100
variable {s : Scale} {A : Type}

def supportSize (v : A → ℤ) := Nat.card {i // v i ≠ 0}
namespace Soup
variable (S : Soup s)

def group (m : Multiset S.Row) (k : S.Key) := m.filter fun r => S.key r = k
def sparsity (m : Multiset S.Row) :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) + supportSize (S.charges (S.group m k)))

structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 30000)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  count : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B maxPart
end Soup

lemma supportSize_eq [Fintype A] (v : A → ℤ) :
    supportSize v = ∑ a, if v a = 0 then 0 else 1 := by
  rw [supportSize,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Finset.card_filter,ne_eq,ite_not]

lemma supportSize_le [Finite A] (v : A → ℤ) : supportSize v ≤ Nat.card A :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

@[simp] lemma supportSize_zero [Finite A] : supportSize (0 : A → ℤ) = 0 := by
  let := Fintype.ofFinite A
  simp [supportSize_eq]

lemma supportSize_case {C : Type} [Finite A] [Finite C] (v : A ⊕ C → ℤ) :
    supportSize v = supportSize (fun i => v (.inl i)) + supportSize (fun j => v (.inr j)) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite C
  simp only [supportSize_eq,Fintype.sum_sum_type]

end SumProductProof

end

