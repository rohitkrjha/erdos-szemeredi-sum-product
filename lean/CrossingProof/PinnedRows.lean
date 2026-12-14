import CrossingProof.PlanTotals
import CrossingProof.SignedTotals
import CrossingProof.PinEvaluation

/- Chapter 8. §8.5. Check all three global inequalities at once, then identify valid multisets at each pin and prove equality of the two integer counts. -/
set_option autoImplicit false
set_option maxHeartbeats 1470000
noncomputable section
open Classical
namespace SumProductProof.Host.Sim.Session

open Codec
variable {s : Scale} [s.Ample] {A : Soup s} {S : Sim A} (J : S.Session)

open Slots
variable (i : s.Pin)

lemma tally_spec (r : Tape A) :
    (∀ j, J.tally i r j ≤ 0) ↔
      (contents r).card ≤ A.cap ∧ A.exponent (contents r) = -(i.val : ℤ) := by
  have h0 : J.tally i r 0 = -(A.cap : ℤ) + (contents r).card := by
    rw [tally_eq]
    change -(A.cap : ℤ) + ((contents r).map (fun _ => (1 : ℤ))).sum = _
    simp
  have h1 : J.tally i r 1 = i.val + A.exponent (contents r) := J.tally_eq i r 1
  have h2 : J.tally i r 2 = -(i.val : ℤ) + -A.exponent (contents r) :=
    (J.tally_eq i r 2).trans (congrArg₂ (· + ·) rfl (Multiset.sum_map_neg (f:=A.exp)))
  constructor
  · intro h
    have a := h 0
    have b := h 1
    have c := h 2
    omega
  · intro h j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl|rfl|rfl <;> omega

def Pinned (m : Multiset A.Row) := A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

lemma admissible_plans (r : Tape A) :
    Admissible J.input i (J.plans i r) ↔
      Monotone (J.ord ∘ r) ∧ J.Pinned i (contents r) := by
  rw [← J.queue_plans i]
  constructor
  · intro a
    obtain ⟨cap,e⟩ := (J.tally_spec i r).mp a.special
    refine ⟨a.sorted,⟨cap,by omega,by omega,fun c => ?_⟩,e⟩
    rw [← J.box_plans i]
    exact a.box (S.box c)
  · rintro ⟨ord,a,e⟩
    refine ⟨J.permitted_plans i r,ord,fun b => ?_,(J.tally_spec i r).mpr ⟨a.size,e⟩⟩
    by_cases h : b ∈ Set.range S.box
    · obtain ⟨c,rfl⟩ := h
      rw [box_plans]
      exact a.charges c
    · rw [J.box_outside i r h]
      exact Int.natCast_nonneg _

abbrev Good := {r : Tape A // Monotone (J.ord ∘ r) ∧ J.Pinned i (contents r)}

lemma score_good : score J.input i = ∑ᶠ r : J.Good i, A.weights (contents r.val) := by
  unfold score
  refine sum_on_support (fun r => ⟨J.plans i r.val,(J.admissible_plans i _).mpr r.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun r => J.weights_plans i r.val) ?_
  rintro ⟨v,hv⟩ _
  obtain ⟨r,rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨r,(J.admissible_plans i _).mp hv⟩,rfl⟩

lemma score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  rw [J.score_good, Soup.pinCounts]
  symm
  refine sum_on_support (fun r => ⟨contents r.val,r.property.2.1⟩) ?_ ?_ ?_
  · intro r t e
    exact Subtype.ext (Slots.unique J.ord_injective r.property.1 t.property.1 (congrArg Subtype.val e))
  · intro r
    exact ite_eq_left r.property.2.2
  · rintro ⟨m,hm⟩ u
    have e : A.exponent m = -(i.val : ℤ) := by
      by_contra h
      exact u (ite_eq_right h)
    obtain ⟨r,hr,rfl⟩ := Slots.exists_sorted J.ord m (hm.size.trans (places S))
    exact ⟨⟨r,hr,hm,e⟩,rfl⟩

end SumProductProof.Host.Sim.Session

end

