import CrossingProof.ClearUnused

/- Chapter 8. §8.7. Extend the entire output array to the exact width required by the host. Every added entry is zero and the index map is injective. -/
set_option autoImplicit false
set_option maxHeartbeats 1620000
noncomputable section
open Classical
namespace SumProductProof.Second

open Codec Soup
variable {s : Scale} {X Y C D I : Type} {n m : ℕ}
  {x : Codec X} {y : Codec Y} {c : Codec C} {d : Codec D}

variable {A : Soup s} {c₀ : Codec A.Coord} {q : X → A.Coord → ℤ} [s.Ample]

lemma Emit.pad (a : Emit s x c₀ 11 q) :
    ∃ p : A.Postings q, ∀ j, c₀.Easy (fan s) x.src (s.B 2000000) (p.dst j) ∧
      Digits (fan s) x.src (s.B 2000000) (p.amount j) := by
  obtain ⟨v,h⟩ := a
  let i : v.I ↪ Fin (fields s) := (Finite.equivFin v.I).toEmbedding.trans
    (Fin.castLEEmb (v.count.trans (s.B_mono (by decide))))
  let u := Function.extend i v.realDst (fun _ _ => Classical.arbitrary A.Coord)
  let z := Function.extend i v.realAmt (fun _ _ => (0:ℤ))
  refine ⟨⟨u,z,?_,?_⟩,?_⟩
  · intro j r
    by_cases e : j ∈ Set.range i
    · obtain ⟨k,rfl⟩ := e
      rw [show z (i k) = v.realAmt k from i.injective.extend_apply _ _ _]
      exact v.real_small k r
    rw [show z j = (fun _ => 0) from Function.extend_apply' _ _ _ e]
    exact Nat.zero_le _
  · intro r
    rw [h,v.real_net]
    apply Fintype.sum_of_injective i i.injective
    · intro j e
      simp only [z,Function.extend_apply' _ _ j e,postAt_zero]
    intro j
    simp only [u,z,i.injective.extend_apply]
  intro j
  change c₀.Easy _ _ _ (u j) ∧ Digits _ _ _ (z j)
  by_cases e : j ∈ Set.range i
  · obtain ⟨k,rfl⟩ := e
    simp only [u,z,i.injective.extend_apply]
    exact ⟨v.real_easy k,v.real_digits k⟩
  simp only [u,z,Function.extend_apply' _ _ _ e]
  exact ⟨.const _,.const _⟩

end SumProductProof.Second

end

