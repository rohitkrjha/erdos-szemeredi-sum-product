import BoardWireBudget
import BoardPacketAction

/- Move a discrepancy array from its two axes to the four
list sites. The label at M controls the entire family of probes. -/
set_option autoImplicit false
set_option maxHeartbeats 1270000
namespace ResidualTransfer
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open FourSites PacketAction Placement
open scoped Kronecker
variable {K I X Y D Q U W B V : Type} [CommSemiring K] [Fintype U] [Fintype V]
    [Fintype B] [Fintype Y] [Finite X] [Finite D] [Finite I]

def box (E : I → D → D → Matrix V B K) (z : D × (I × D) × B × V) :=
  E z.2.1.1 z.1 z.2.1.2 z.2.2.2 z.2.2.1

lemma send (x : D → X) (y : D → Y) (i : Q → I)
    (E : I → D → D → Matrix V B K) (S : Q → Matrix U W K)
    (Δ : Reader Y B W V U K) (g t : ℝ) :
    ((quad (L t) (M t) (L 0) (M 0) D (I × D) B V).prod
      ((Board.wire A (L t) X).prod ((Board.wire (M t) (T g) (Y × U)).prod
        ((Board.wire A (L 0) B).prod (Board.wire (M 0) (T g) V))))).Res
        (tmul (box E) (tmul (wire X K) (tmul (wire (Y × U) K)
          (tmul (wire B K) (wire V K))))) (disp g t X D Y Q W B)
        (PacketAction.residual x y i E S Δ) := by
  let Aux := (V × U) × (Y × U) × B × V
  let R := Result X D Y Q W B
  let r (p : R × Aux) :=
    ((p.1.1.1.2.1,(i p.1.1.2.1,p.1.1.1.2.2.1),p.2.2.2),
      (p.1.1.1.1,x p.1.1.1.2.1),(p.2.2.1,(p.1.1.1.2.2.2,p.2.1.2)),
      (p.1.2.1,p.2.2.2.1),(p.2.2.2.2,p.2.1.1))
  let s (p : R × Aux) :=
    if p.2.2.1.1 = y p.1.1.1.2.2.1 then S p.1.1.2.1 p.2.2.1.2 p.1.1.2.2.1 else 0
  let d (p : R × Aux) := Δ p.1.1.1.2.2.2 (p.1.2.2,p.1.1.2.2.2) p.2.1
  refine contract (N:=quad (T g) (M t) (L 0) (M 0) (V × U) (Y × U) B V)
    (f:=r) (g:=fun p => s p * d p) ?_
    (Board.Pure.mul (Board.At.pure (s:=M t) ?_) (Board.At.pure (s:=T g) ?_)) ?_
  · intro _ _ _ h
    exact ⟨⟨h.1.1.1.2.1,(fun a => Prod.ext (congrArg i (h.1.1.2.1 a)) (h.1.1.1.2.2.1 a)),
        h.2.2.2⟩,⟨h.1.1.1.1,fun a => congrArg x (h.1.1.1.2.1 a)⟩,
      ⟨h.2.2.1,fun a => by simp only [r,h.1.1.1.2.2.2 a,h.2.1 a]⟩,
      ⟨h.1.2.1,h.2.2.2.1⟩,h.2.2.2.2,fun a => congrArg Prod.fst (h.2.1 a)⟩
  · intro _ _ h
    simp only [s,h.2.2.1 rfl,h.1.1.1.2.2.1 rfl,h.1.1.2.1 rfl,h.1.1.2.2.1 rfl]
  · intro _ _ h
    simp only [d,h.1.1.1.2.2.2 rfl,h.1.2.2 rfl,h.1.1.2.2.2 rfl,h.2.1 rfl]
  · intro z
    simp only [PacketAction.residual,Matrix.mul_apply,Matrix.kroneckerMap_apply,
      Aux,R,tmul_apply,box,r,d,s,Fintype.sum_prod_type,wire,
      Prod.mk.injEq,ite_and,ite_mul,mul_ite,zero_mul,mul_zero,mul_one]
    simp [Finset.sum_ite_irrel]
    split_ifs <;> simp_all [mul_comm,mul_assoc]
variable {p e : ℕ} [Fact p.Prime] {ω c g t : ℝ} [Finite Q] [Finite W]

def fee (g t : ℝ) (X Y B V U : Type) :=
  dist A (L t)*log (Nat.card X) + (dist (M t) (T g)*log (Nat.card (Y × U)) +
    (dist A (L 0)*log (Nat.card B) + dist (M 0) (T g)*log (Nat.card V)))

lemma bound (x : D → X) (y : D → Y) (i : Q → I)
    {E : I → D → D → Matrix V B (ZMod p)} (S : Q → Matrix U W (ZMod p))
    (Δ : Reader Y B W V U (ZMod p))
    (hc : Fits p ω e (pads g t) (quad (L t) (M t) (L 0) (M 0) D (I × D) B V) (box E) c) :
    Fits p ω e (pads g t) (disp g t X D Y Q W B) (PacketAction.residual x y i E S Δ)
      (c+fee g t X Y B V U) :=
  (hc.product ((Lift.line ready.geom A (L t) X).product ((Lift.line ready.geom (M t) (T g) (Y × U)).product
    ((Lift.line ready.geom A (L 0) B).product (Lift.line ready.geom (M 0) (T g) V))))).move (send x y i E S Δ g t)

end
end ResidualTransfer
