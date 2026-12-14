import CrossingProof.Quantiles
import CrossingProof.LocalChoice

/- Chapter 8. §8.3. Compare candidates by decreasing load and then by leader name. Different positions reporting the same neighbor still select a unique key. -/
set_option autoImplicit false
set_option maxHeartbeats 920000
noncomputable section
open Classical
namespace SumProductProof.Separator

open Finset
variable {M : ℕ}

abbrev Before (i j : Fin M) (a b : ℕ) := b < a ∨ (a = b ∧ i < j)

lemma before_wf {T : Type} [Finite T] (q : T → Fin M) (u : T → ℕ) :
    WellFounded (fun i j => Before (q i) (q j) (u i) (u j)) := by
  let r i j := Before (q i) (q j) (u i) (u j)
  have : IsTrans _ r := ⟨by intros;unfold r Before at *;omega⟩
  have : Std.Irrefl r := ⟨by intros;unfold r Before at *;omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r

def Pick (i : Fin M) (q : Trial → Fin M) (u : Trial → ℕ) (P : Trial → Prop) (x : Fin M) :=
  ((∀ k, ¬P k) ∧ x = i) ∨
    ∃ k, P k ∧ x = q k ∧ ∀ l, P l → ¬ Before (q l) (q k) (u l) (u k)

lemma pick (i : Fin M) (q : Trial → Fin M) (u : Trial → ℕ) (P : Trial → Prop) :
    ∃! x, Pick i q u P x := by
  by_cases e : ∃ k, P k
  · obtain ⟨k,hk,first⟩ := (before_wf q u).has_min {k | P k} e
    change P k at hk
    change ∀ l, P l → ¬ Before (q l) (q k) (u l) (u k) at first
    refine ⟨q k,.inr ⟨k,hk,rfl,first⟩,?_⟩
    rintro y (⟨no,_⟩|⟨l,hl,rfl,g⟩)
    · exact (no k hk).elim
    have a := first l hl
    have b := g k hk
    unfold Before at a b
    omega
  simp [Pick,not_exists.mp e]

end SumProductProof.Separator

end

