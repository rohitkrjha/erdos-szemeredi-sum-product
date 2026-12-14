import CrossingProof.ChoosePatches
import CrossingProof.Volume

/- Chapter 8. §8.4. New assemblies have at most twelve times the old size. Count records in three stages, by description and choice, vertex, and bounded numerical state. -/
set_option autoImplicit false
set_option maxHeartbeats 1720000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Params.Correct

open CutDeck
variable {p : Params} {D : Type} {b w Z n : ℕ} {U : CutDeck b D p.rate p.K}
variable {G : CostGate D} {A : U.Catalog (Extended D)} (h : p.Correct w Z n G A)
include h

lemma size {x : Fin b → Bool} (c : A.output.Cfg x) : c.rows.card ≤ 12*n := by
  obtain ⟨P⟩ := exhibit (A.back c)
  obtain ⟨j,e⟩ := A.surj P c rfl
  rw [← e,A.size]
  have a := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (h.alt (P.d i) (j i)).size
  rw [← Finset.mul_sum,P.size] at a
  exact a.trans (Nat.mul_le_mul_left _ (h.ready.size _))

lemma tiles (hw : 12*p.K ≤ w) : Nat.card A.output.R ≤ 2^(6*w) := by
  have d : Nat.card U.Desc ≤ 2^w :=
    (card_desc U).trans ((Nat.pow_le_pow_left (by omega) _).trans h.ready.vocabulary)
  have t : Nat.card A.Tag ≤ 2^w * 2^(2*patchBits w) :=
    card_semidirect d fun i => (Nat.card_fin _).trans_le (h.count i)
  have v (t : A.Tag) : Nat.card (A.win t).V ≤ 2^w := (h.alt t.1 t.2).size.trans
    ((Nat.mul_le_mul_left _ t.1.small).trans (hw.trans Nat.lt_two_pow_self.le))
  apply (card_semidirect t v).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold patchBits; omega)

omit h in
lemma full_records {E : Type} {V : Deck b E} {t m k : ℕ} (a : Nat.card V.R ≤ m)
    (s : ∀ r, V.heat r ≤ t → Nat.card (V.rule r).state ≤ k) :
    Nat.card {r // V.full.heat r ≤ t} ≤ m*k := by
  let g : {r // V.full.heat r ≤ t} → ((r : {r // V.heat r ≤ t}) × (V.rule r.val).state) :=
    fun r => ⟨⟨r.1.1,r.2⟩,r.1.2⟩
  have i : Function.Injective g :=
    Function.LeftInverse.injective (g:=fun z => ⟨⟨z.1.1,z.2⟩,z.1.2⟩) (fun _ => rfl)
  refine (Nat.card_le_card_of_injective _ i).trans (card_semidirect ?_ ?_)
  · exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans a
  exact fun r => s _ r.property

lemma records (hw : 12*p.K ≤ w) (t : ℕ) :
    Nat.card {r // A.output.full.heat r ≤ t} ≤ 2^((t+1)*(2^20*w)) := by
  have s (r : A.output.R) (a : A.output.heat r ≤ t) :
      Nat.card (A.output.rule r).state ≤ 2^(1000*(t+1)*patchBits w) :=
    ((h.alt r.1.1 r.1.2).states r.2).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ a))))
  apply (full_records (h.tiles hw) s).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold patchBits
  ring_nf
  omega

end SumProductProof.Grammar.Params.Correct

end

