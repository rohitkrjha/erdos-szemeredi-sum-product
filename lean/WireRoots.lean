import WireAllowance

/- Keeping one free tensor in the induction allows a group of n equal
factors to absorb a single outstanding wire. The other n − 1 copies
are charged at their integral cost. -/
set_option autoImplicit false
set_option maxHeartbeats 875000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y Z W : Type} [Finite X] [Finite Y] [Finite Z] [Finite W]
    {B : Board S X} {C : Board S Y} {D : Board S Z} {E : Board S W}
    {x : X → ℤ} {y : Y → ℤ} {z : Z → ℤ} {w : W → ℤ}
    {H : Book S} {p n : ℕ} {ρ a b c : ℝ} {R : S → S → Prop}

omit [Finite X] in
lemma Board.takeAlong {f : X → Y} (hf : B.Local C f) (e : ∀ i, x i = y (f i)) :
    C.Res y B x := by
  rw [show x = fun i => y (f i) from funext e]
  exact Board.res_pull y hf

lemma Board.Res.add_copies
    (h : (C.prod D).Res (Ledger.tmul y z) (B.pow (n+1)) (tpow x (n+1)))
    (E : Board S W) (w : W → ℤ) :
    ((C.prod E).prod (D.prod (E.pow n))).Res
      (Ledger.tmul (Ledger.tmul y w) (Ledger.tmul z (tpow w n)))
      ((B.prod E).pow (n+1)) (tpow (Ledger.tmul x w) (n+1)) := by
  let f : ((Y × Z) × (Fin (n+1) → W)) → (Y × W) × (Z × (Fin n → W)) :=
    fun a => ((a.1.1,a.2 0),(a.1.2,fun i => a.2 i.succ))
  let g : (Fin (n+1) → X × W) → (Fin (n+1) → X) × (Fin (n+1) → W) :=
    fun a => (Prod.fst ∘ a,Prod.snd ∘ a)
  refine Board.Res.trans ?_ ((h.tmul ((E.pow (n+1)).res_refl (tpow w (n+1)))).trans ?_)
  · refine Board.takeAlong (f:=f)
      (fun _ _ _ h => ⟨⟨h.1.1,h.2 0⟩,h.1.2,fun i => h.2 i.succ⟩) ?_
    intro a
    simp only [f,tmul_apply,tpow_apply,Fin.prod_univ_succ]
    ring
  refine Board.takeAlong (f:=g)
    (fun _ _ _ h => ⟨fun i => (h i).1,fun i => (h i).2⟩) ?_
  intro a
  simp only [g,tmul_apply,tpow_apply,Function.comp_apply,Finset.prod_mul_distrib]


lemma Ride.with_aux (h : Ride H p ρ R C y b)
    (hz : H.val D z ≤ ↑c)
    (e : (C.prod D).Res (tmul y z) (B.pow (n+1)) (tpow x (n+1)))
    (hu : b+c ≤ ((n:ℝ)+1)*a) : Ride H p ρ R B x a := by
  induction h generalizing X Z c a with
  | plain h =>
    apply Ride.plain
    apply Plain.root (Nat.succ_pos n)
    exact (((h.product (Plain.initial hz p ρ)).move e).mono (by simpa using hu))
  | @drop _ _ _ _ _ s t hr J _ _ _ ih =>
    apply Ride.drop hr J
    refine ih (H.product hz (H.power_le (H.val_le_real (Board.wire s t J) (wire J ℤ)) n))
      (e.add_copies _ _) ?_
    unfold Book.cost
    linarith only [hu]

lemma Ride.root (hm : 0 < n)
    (h : Ride H p ρ R (B.pow n) (tpow x n) (n*a)) : Ride H p ρ R B x a := by
  cases n with
  | zero => exact (lt_irrefl _ hm).elim
  | succ n =>
    let D := B.pow 0
    apply h.with_aux (D:=D) (z:=1) (c:=0) (n:=n)
    · rw [H.single,WithBot.coe_zero]
    · exact Board.takeAlong (f:=fun z => (z,fun i => Fin.elim0 i))
        (fun _ _ _ e => ⟨e,fun i => Fin.elim0 i⟩) (fun _ => by simp)
    · simp


end
end Ledger
