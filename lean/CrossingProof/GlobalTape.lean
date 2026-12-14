import CrossingProof.SeatWitness
import CrossingProof.PlanCount
import CrossingProof.SortedSlots

/- Chapter 8. §8.5. Use the high address bits for the site. A tape records just the optional row at each ordinary seat, ordered by its global position. -/
set_option autoImplicit false
set_option maxHeartbeats 1470000
noncomputable section
open Classical
namespace SumProductProof.Host.Sim.Session

open Codec
variable {s : Scale} [s.Ample] {A : Soup s} {S : Sim A} (J : S.Session)

abbrev Place (s : Scale) := Pos (s.L+qh s)
abbrev Tape (A : Soup s) := Place s → Option A.Row

omit [s.Ample] in
lemma places (S : Sim A) : A.cap ≤ Fintype.card (Place s) := by
  change A.cap ≤ Fintype.card (Fin (2^(s.L+qh s)))
  rw [Fintype.card_fin,pow_add,pow_qh]
  exact S.small

variable (i : s.Pin)
def plans (r : Tape A) : Plans s :=
  fun p a => a.elim (J.ext (header J.input i p)) (fun k => J.ord (r (slot s _ (p,k))))

lemma permitted_plans (r : Tape A) : Permitted J.input i (J.plans i r) := by
  rintro p (_|k)
  · exact (J.forced_ext ..).mpr rfl
  · exact (J.forced_ord _).mpr ⟨_,rfl⟩

lemma plans_surj {v : Plans s} (h : Permitted J.input i v) : ∃ r, J.plans i r = v := by
  choose t ht using fun p k => (J.forced_ord _).mp (h p (some k))
  refine ⟨flatten s _ t,funext fun p => funext ?_⟩
  rintro (_|k)
  · exact (J.forced_ext ..).mp (h p none)
  · change J.ord (flatten s _ t (slot s _ (p,k))) = _
    rw [flatten_slot,ht]

lemma queue_plans (r : Tape A) : queue (J.plans i r) = J.ord ∘ r := by
  funext j
  obtain ⟨⟨p,k⟩,rfl⟩ := (slot s (qh s)).surjective j
  rw [queue,flatten_slot]
  rfl

lemma plans_injective : Function.Injective (J.plans i) := by
  intro r t e
  have g := congrArg queue e
  rw [J.queue_plans,J.queue_plans] at g
  exact funext fun j => J.ord_injective (congrFun g j)

@[to_additive]
lemma prod_plans {M : Type} [CommMonoid M] (r : Tape A) (f : Payload s → M) :
    (∏ p, ∏ a, f (J.plans i r p a).body) =
      (∏ p, f (S.exterior (header J.input i p))) * ∏ j, f (S.padded (r j)) := by
  simp only [Fintype.prod_option,Finset.prod_mul_distrib]
  rw [← (slot s (qh s)).prod_comp (fun j => f (S.padded (r j))),Fintype.prod_prod_type]
  rfl

end SumProductProof.Host.Sim.Session

end

