import BoardListArrays

/- One operation at M inserts all of the probes, and an
independent operation at L sends the input symbol. -/
set_option autoImplicit false
set_option maxHeartbeats 970000
namespace StackUpper
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays Placement FourSites
variable {X D Y Q U W K : Type} [CommSemiring K] [Finite X] [Fintype D] [Fintype Y] [Fintype U]
  (x : D → X) (y : D → Y) (g t : ℝ)

lemma supply (R : Q → Matrix D D K) (S : Q → Matrix U W K) :
    ((Board.wire A (L t) X).prod ((Board.wire (L t) (M t) D).prod
      (Board.wire (M t) (T g) (Y × U)))).Res
        (tmul (wire X K) (tmul (wire D K) (wire (Y × U) K)))
      (layout g t X D Y Q W U) (pile x y R S) := by
  let aux := D × Y × U
  let B := Index X D Y Q W U
  let send (p : B × aux) := ((p.1.1.1,x p.1.1.2.1),
    (p.1.1.2.1,p.2.1),(p.2.2,(p.1.1.2.2.2,p.1.2.2.2)))
  let weight (p : B × aux) := if p.2.2.1 = y p.1.1.2.2.1 then
    R p.1.2.1 p.1.1.2.2.1 p.2.1 * S p.1.2.1 p.2.2.2 p.1.2.2.1 else 0
  refine contract (N:=Board.atom (M t) aux) (f:=send) ?_
    (g:=weight) (Board.At.pure (s:=M t) ?_) ?_
  · intro s z u h
    exact ⟨⟨h.1.1.1,fun e => congrArg x (h.1.1.2.1 e)⟩,
      ⟨h.1.1.2.1,fun e => congrArg Prod.fst (h.2 e)⟩,
      (fun e => congrArg Prod.snd (h.2 e)),
      (fun e => Prod.ext (h.1.1.2.2.2 e) (h.1.2.2.2 e))⟩
  · intro z u h
    simp only [weight,h.2 rfl,h.1.1.2.2.1 rfl,h.1.2.1 rfl,h.1.2.2.1 rfl]
  · intro z
    simp only [aux,B,Fintype.sum_prod_type,tmul_apply,send,weight,wire,
      ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Prod.mk.injEq,ite_and]
    simp [pile,tile,ite_and,ite_mul,Finset.sum_ite_irrel]
    split_ifs <;> simp_all

variable [Nonempty X] [Nonempty D] [Nonempty Y] [Nonempty U] [Finite Q] [Finite W]

lemma bound (R : Q → Matrix D D ℚ) (S : Q → Matrix U W ℚ) :
    charges.qval (layout g t X D Y Q W U) (pile x y R S) ≤ ↑(floorCost g t X D Y U) := by
  have hb := charges.qcontract (supply x y g t R S)
  rw [charges.qpair,charges.qpair,charges.qwire,charges.qwire,charges.qwire,ready.geom.segment,
    ready.geom.segment,ready.geom.segment,LM,Nat.card_prod,Nat.cast_mul,
    Real.log_mul (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),
    ← WithBot.coe_add,← WithBot.coe_add] at hb
  refine hb.trans_eq (WithBot.coe_eq_coe.mpr ?_)
  unfold floorCost baseCost
  ring

lemma single (R : Matrix D D ℚ) :
    charges.qval (board g t X D Y) (tile x y R) ≤ ↑(baseCost g t X D Y) := by
  let P : Unit → Matrix Unit Unit ℚ := fun _ => 1
  have hb := bound x y g t (fun _ : Unit => R) P
  simp [floorCost] at hb
  refine le_trans (charges.qpull (f:=fun z => (z,(),(),())) ?_ ?_) hb
  · exact fun _ _ _ h => ⟨h,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  · intro z
    simp [pile,P]

end
end StackUpper
