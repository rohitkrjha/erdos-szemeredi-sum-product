import CrossingProof.SummaryData

/- Chapter 8. §8.7. Comparing the two sorted support lists at every cut gives entrywise equality. Conversely the order enumeration of the support yields a list of exactly its cardinality. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Second

variable {C : Type} [LinearOrder C] [Finite C] {m n : ℕ}

omit [Finite C] in
lemma Canonical.sum {v : Vector C n m} (h : Canonical v) [Fintype C] (f : C → ℤ) :
    ∑ i, f (v i).1 = ∑ c, if read v c = 0 then 0 else f c := by
  apply Fintype.sum_of_injective _ h.1.injective
  · intro c e
    exact ite_eq_left (byContradiction fun g => e ((h.support c).mp g))
  intro i
  exact (ite_eq_right ((h.support _).mpr ⟨i,rfl⟩)).symm

lemma Canonical.unique {v w : Vector C n m} (h : Canonical v) (k : Canonical w)
    (e : read v = read w) : v = w := by
  let := Fintype.ofFinite C
  have a (f : C → ℤ) : ∑ i, f (v i).1 = ∑ i, f (w i).1 := by rw [h.sum f,k.sum f,e]
  funext i
  have t := le_antisymm (Slots.at_cut k.1.monotone h.1.monotone (fun f => (a f).symm) i)
    (Slots.at_cut h.1.monotone k.1.monotone a i)
  refine Prod.ext t (Subtype.ext ?_)
  rw [← read_at h.1.injective i,← read_at k.1.injective i,e,t]

lemma canonical_vector (q : C → ℤ) (b : ∀ c, (q c).natAbs ≤ 2^n) :
    ∃ v : Vector C n (supportSize q), Canonical v ∧ read v = q := by
  let U := {c // q c ≠ 0}
  let := Fintype.ofFinite U
  let f := (Fintype.orderIsoFinOfCardEq U (show Fintype.card U = supportSize q from
    Nat.card_eq_fintype_card.symm))
  let v : Vector C n (supportSize q) := fun i => ((f i).1,⟨q (f i).1,b _⟩)
  have a : Canonical v := ⟨fun _ _ h => f.strictMono h,fun i => (f i).2⟩
  refine ⟨v,a,funext fun c => ?_⟩
  by_cases e : q c = 0
  · rw [read_off v,e]
    exact fun i h => (f i).2 ((congrArg q h.symm).trans e)
  obtain ⟨i,hi⟩ := f.surjective ⟨c,e⟩
  have hi' : (v i).1 = c := congrArg Subtype.val hi
  rw [← hi',read_at a.1.injective]

end SumProductProof.Second

end

