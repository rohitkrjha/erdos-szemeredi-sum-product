import WireAddition
import WireRoots

/- Closing the upper bounds under arbitrarily small losses permits
passage to limits without constructing a real-valued local price. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} [Finite X] [Finite Y] {B : Board S X} {C : Board S Y}
    {x z : X → ℤ} {y : Y → ℤ} {H : Book S} {p n : ℕ} {ρ a b : ℝ}
    {R R' : S → S → Prop} {D : Finset S}

def Tight (H : Book S) (p : ℕ) (ρ : ℝ) (R : S → S → Prop)
    (B : Board S X) (x : X → ℤ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Ride H p ρ R B x (a+ε)

lemma Ride.close (h : Ride H p ρ R B x a) : Tight H p ρ R B x a :=
  fun _ he => h.mono (le_add_of_nonneg_right he.le)

lemma Plain.close (h : Plain H p ρ B x a) (R : S → S → Prop) :
    Tight H p ρ R B x a := (Ride.plain h).close

namespace Tight

lemma tight (h : ∀ ε : ℝ, 0 < ε → Tight H p ρ R B x (a+ε)) :
    Tight H p ρ R B x a := fun _ he =>
  (h _ (half_pos he) _ (half_pos he)).mono (le_of_eq (by ring))

lemma mono (h : Tight H p ρ R B x a) (e : a ≤ b) : Tight H p ρ R B x b :=
  fun _ he => (h _ he).mono (by gcongr)

lemma more (h : Tight H p ρ R B x a) (hr : ∀ s t, R s t → R' s t) :
    Tight H p ρ R' B x a := fun _ he => (h _ he).more hr

lemma initial (h : H.val B x ≤ ↑a) : Tight H p ρ R B x a :=
  (Plain.initial h p ρ).close R

lemma zero (H : Book S) (p : ℕ) (ρ : ℝ) (R : S → S → Prop) (B : Board S X) (a : ℝ) :
    Tight H p ρ R B 0 a := initial (by rw [H.zero];exact bot_le)

lemma move (h : Tight H p ρ R B x a) (e : B.Res x C y) : Tight H p ρ R C y a :=
  fun _ he => (h _ he).move e

lemma pull (h : Tight H p ρ R B x a) {f : Y → X} (hf : C.Local B f)
    (e : ∀ i, y i = x (f i)) : Tight H p ρ R C y a :=
  h.move (Board.takeAlong hf e)

lemma neg (h : Tight H p ρ R B x a) : Tight H p ρ R B (-x) a := by
  apply h.move
  have hr := Board.res_pull_mul x (f:=id) (C:=B) (fun _ _ _ h => h)
    (B.pure_const (-1:ℤ))
  convert hr using 1
  ext i
  simp

lemma product (h : Tight H p ρ R B x a) (k : Tight H p ρ R C y b) :
    Tight H p ρ R (B.prod C) (tmul x y) (a+b) := fun _ he =>
  ((h _ (half_pos he)).product (k _ (half_pos he))).mono (le_of_eq (by ring))

lemma add (h : Tight H p ρ R B x a) (k : Tight H p ρ R B z a)
    (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R) :
    Tight H p ρ R B (x+z) (a+H.toll D) := fun _ he =>
  ((h _ he).add (k _ he) hD hs hr).mono (le_of_eq (by ring))


lemma power (h : Tight H p ρ R B x a) (n : ℕ) :
    Tight H p ρ R (B.pow n) (tpow x n) (n*a) := by
  by_cases h0 : n = 0
  · subst n
    apply initial
    rw [show tpow x 0 = 1 by ext; simp,H.single]
    simp
  intro ε he
  exact ((h (ε/n) (by positivity)).power n).mono
    (le_of_eq (by rw [mul_add,mul_div_cancel₀ ε (show (n:ℝ) ≠ 0 by positivity)]))

lemma root (hn : 0 < n) (h : Tight H p ρ R (B.pow n) (tpow x n) (n*a)) :
    Tight H p ρ R B x a := fun ε he =>
  Ride.root hn ((h (n*ε) (by positivity)).mono (by rw [mul_add]))

lemma drop {s t : S} (hr : R s t) (J : Type) [Finite J] [Nonempty J]
    (h : Tight H p ρ R (B.prod (Board.wire s t J)) (tmul x (wire J ℤ))
      (a + H.cost s t J)) : Tight H p ρ R B x a := fun _ he =>
  Ride.drop hr J ((h _ he).mono (le_of_eq (by ring)))

end Tight


end
end Ledger
