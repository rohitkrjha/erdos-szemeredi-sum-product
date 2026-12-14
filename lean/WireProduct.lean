import WireAllowance

/- Product rules do not enlarge the set of allowed wire placements. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} [Finite X] [Finite Y] {B : Board S X} {C : Board S Y}
    {x : X → ℤ} {y : Y → ℤ} {H : Book S} {p : ℕ} {ρ a b : ℝ}
    {R : S → S → Prop}

lemma Ride.swap (h : Ride H p ρ R (B.prod C) (tmul x y) a) :
    Ride H p ρ R (C.prod B) (tmul y x) a :=
  h.pull (f:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => mul_comm _ _)

lemma Ride.prepend (hy : Ride H p ρ R C y b) (hx : Plain H p ρ B x a) :
    Ride H p ρ R (B.prod C) (tmul x y) (a+b) := by
  induction hy with
  | plain h => exact .plain (hx.product h)
  | drop hr J _ ih =>
    apply Ride.drop hr J
    rw [add_assoc]
    exact ih.pull (f:=fun z => (z.1.1,z.1.2,z.2))
      (fun _ _ _ e => ⟨e.1.1,e.1.2,e.2⟩) (fun _ => mul_assoc _ _ _)

lemma Ride.product (hx : Ride H p ρ R B x a) (hy : Ride H p ρ R C y b) :
    Ride H p ρ R (B.prod C) (tmul x y) (a+b) := by
  induction hy with
  | plain h =>
    rw [add_comm]
    exact (hx.prepend h).swap
  | drop hr J _ ih =>
    apply Ride.drop hr J
    rw [add_assoc]
    exact ih.pull (f:=fun z => (z.1.1,z.1.2,z.2))
      (fun _ _ _ e => ⟨e.1.1,e.1.2,e.2⟩) (fun _ => mul_assoc _ _ _)

lemma Ride.power (hx : Ride H p ρ R B x a) (n : ℕ) :
    Ride H p ρ R (B.pow n) (tpow x n) (n*a) := by
  induction n with
  | zero =>
    apply Ride.plain
    apply Plain.initial
    rw [show tpow x 0 = 1 by ext; simp,H.single]
    simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*a)]
    refine (hx.product ih).pull (f:=peel n X) (fun s z z' => (peel_rel B s z z').mp) ?_
    intro z
    rw [tpow,Fin.prod_univ_succ]
    rfl


end
end Ledger
