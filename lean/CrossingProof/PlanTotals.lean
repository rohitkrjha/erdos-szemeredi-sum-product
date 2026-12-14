import CrossingProof.GlobalTape

/- Chapter 8. §8.5. Separate the exterior contributions once per processor, and the row contributions once per occurrence. This accounts also for zero row weights. -/
set_option autoImplicit false
set_option maxHeartbeats 1470000
noncomputable section
open Classical
namespace SumProductProof.Host.Sim.Session

open Codec
variable {s : Scale} [s.Ample] {A : Soup s} {S : Sim A} (J : S.Session)

open Slots
variable (i : s.Pin) (r : Tape A)

lemma prod_by_contents {M : Type} [CommMonoid M] (f : Payload s → M) (g : A.Row → M)
    (z : f (blank s) = 1) (u : ∀ a, f (S.row a) = g a) :
    (∏ p, ∏ a, f (J.plans i r p a).body) =
      (∏ p, f (S.exterior (header J.input i p))) * ((contents r).map g).prod := by
  rw [J.prod_plans,prod_contents]
  refine congrArg (_ * ·) (Finset.prod_congr rfl ?_)
  intro j _
  cases r j with
  | none => exact z
  | some a => exact u a

lemma sum_by_contents {M : Type} [AddCommMonoid M] (f : Payload s → M) (g : A.Row → M)
    (z : f (blank s) = 0) (u : ∀ a, f (S.row a) = g a) :
    (∑ p, ∑ a, f (J.plans i r p a).body) =
      (∑ p, f (S.exterior (header J.input i p))) + ((contents r).map g).sum :=
  J.prod_by_contents (M:=Multiplicative M) i r f g z u

lemma weights_plans : weights (J.plans i r) = A.weights (contents r) := by
  have e := J.prod_by_contents i r (fun b => b.wt.val) A.weight rfl (fun _ => rfl)
  change weights _ = (∏ _ : s.pid, (1 : ℤ)) * A.weights _ at e
  rwa [Finset.prod_const_one,one_mul] at e

lemma box_plans (c : A.Coord) :
    (∑ p, ∑ a, notesAmt (J.plans i r p a).body.notes (S.box c)) =
      A.charges (contents r) c + ∑ p, A.extCharge p (J.input p) c := by
  have e := J.sum_by_contents i r (fun b c => notesAmt b.notes (S.box c)) A.charge
    (funext fun c => blank_notes (S.box c)) (fun _ => funext fun _ => S.notes_box _ _ _)
  have m := congrFun e c
  simp only [Pi.add_apply,Finset.sum_apply,exterior,S.notes_box,header] at m
  exact m.trans (add_comm ..)

lemma box_outside {b : Box s} (h : b ∉ Set.range S.box) :
    (∑ p, ∑ a, notesAmt (J.plans i r p a).body.notes b) = 0 := by
  rw [J.sum_plans i r (fun z => notesAmt z.notes b)]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0:ℤ))
  · exact Finset.sum_eq_zero fun _ _ => S.notes_outside S.data.outside _ h
  · apply Finset.sum_eq_zero
    intro j _
    cases r j with
    | none => exact blank_notes b
    | some a => exact S.notes_outside S.data.ordinary a h

def tally (j : Fin 3) := ∑ p, ∑ a, ((J.plans i r p a).body.special j).val

lemma tally_eq (j : Fin 3) :
    J.tally i r j = (three S.cap (pin i) j).val +
      ((contents r).map (fun a => (three oneAmt (S.exponent a) j).val)).sum := by
  refine (J.sum_by_contents i r (fun b => (b.special j).val)
    (fun a => (three oneAmt (S.exponent a) j).val) rfl (fun _ => rfl)).trans ?_
  refine congrArg (· + _) ?_
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior,header]
  · intro p _ e
    simp [exterior,header,e,zeroAmt]

end SumProductProof.Host.Sim.Session

end

