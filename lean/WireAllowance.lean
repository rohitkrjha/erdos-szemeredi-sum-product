import SeriesPowers
import SeriesAddition

/- A wire can be left outstanding while bounding a tensor at a prime.
The allowed placements R will be fixed throughout a sum. They may be
enlarged freely for the lower estimate. -/
set_option autoImplicit false
set_option maxHeartbeats 740000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y J : Type} [Finite X] [Finite Y] [Finite J] [Nonempty J]
    {B : Board S X} {C : Board S Y} {x : X → ℤ} {y : Y → ℤ}
    {H : Book S} {p : ℕ} {ρ a b : ℝ} {R R' : S → S → Prop}

lemma wire_live (J : Type) [Nonempty J] : wire J ℤ ≠ 0 := by
  obtain ⟨j⟩ := ‹Nonempty J›
  intro h
  have e := congrFun h (j,j)
  simp [wire] at e

omit [Finite X] [Finite Y] in
lemma tmul_live (hx : x ≠ 0) (hy : y ≠ 0) : tmul x y ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  exact Function.ne_iff.mpr ⟨(i,j),mul_ne_zero hi hj⟩

lemma Book.real_prod (H : Book S) (B : Board S X) (C : Board S Y) (hx : x ≠ 0) (hy : y ≠ 0) :
    H.real (B.prod C) (tmul x y) = H.real B x + H.real C y := by
  apply WithBot.coe_eq_coe.mp
  rw [WithBot.coe_add,← H.val_eq_real B hx, ← H.val_eq_real C hy,← H.pair,
    H.val_eq_real _ (tmul_live hx hy)]

def Book.cost (H : Book S) (s t : S) (J : Type) [Finite J] :=
  H.real (Board.wire s t J) (wire J ℤ)

inductive Ride (H : Book S) (p : ℕ) (ρ : ℝ) (R : S → S → Prop) :
    {X : Type} → [Finite X] → Board S X → (X → ℤ) → ℝ → Prop
  | plain {X : Type} [Finite X] {B : Board S X} {x : X → ℤ} {a : ℝ}
      (h : Plain H p ρ B x a) : Ride H p ρ R B x a
  | drop {X : Type} [Finite X] {B : Board S X} {x : X → ℤ} {a : ℝ}
      {s t : S} (h : R s t) (J : Type) [Finite J] [Nonempty J]
      (h' : Ride H p ρ R (B.prod (Board.wire s t J)) (tmul x (wire J ℤ))
        (a + H.cost s t J)) : Ride H p ρ R B x a

lemma Plain.wire (H : Book S) (p : ℕ) (ρ : ℝ) (s t : S) (J : Type) [Finite J] :
    Plain H p ρ (Board.wire s t J) (wire J ℤ) (H.cost s t J) :=
  Plain.initial (H.val_le_real ..) p ρ


lemma Ride.mono (h : Ride H p ρ R B x a) (ha : a ≤ b) : Ride H p ρ R B x b := by
  induction h generalizing b with
  | plain h => exact .plain (h.mono ha)
  | drop hr J _ ih => exact .drop hr J (ih (by gcongr))

lemma Ride.more (h : Ride H p ρ R B x a) (hr : ∀ s t, R s t → R' s t) :
    Ride H p ρ R' B x a := by
  induction h with
  | plain h => exact .plain h
  | drop he J _ ih => exact .drop (hr _ _ he) J ih

lemma Ride.move (h : Ride H p ρ R B x a) (r : B.Res x C y) : Ride H p ρ R C y a := by
  induction h generalizing Y with
  | plain h => exact .plain (h.move r)
  | drop hr J _ ih => exact .drop hr J (ih (r.tmul (Board.res_refl ..)))

lemma Ride.pull (h : Ride H p ρ R B x a) {f : Y → X}
    (hf : C.Local B f) (e : ∀ i, y i = x (f i)) :
    Ride H p ρ R C y a := by
  rw [show y = fun i => x (f i) from funext e]
  exact h.move (Board.res_pull x hf)


end
end Ledger
