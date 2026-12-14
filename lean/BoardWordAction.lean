import BoardWireBudget
import BoardSelectedPosition

/- Apply a local packet test to the same position at A and T.
Only the position wire and a single packet wire are required. -/
set_option autoImplicit false
set_option maxHeartbeats 1140000
namespace WordAction
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ListArrays FourSites MarkedWords WordDeletion
open PacketAction (act Reader)
open SelectedPosition
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}
variable [CommSemiring K] [NeZero m] [Finite X] [Finite D] [Finite Y]
    [Finite Q] [Finite W] [Fintype U] [Fintype V]

lemma apply_test (F : X → Matrix V B K) (Δ : Reader Y B W V U K)
    (R C : Index X D Y Q W U → K) :
    ((marked (M t) (layout g t X D Y Q W U) (m+1)).prod
      ((Board.wire A (T g) (Fin (m+1))).prod (Board.wire A (T g) V))).Res
      (tmul (word R C (m+1)) (tmul (wire (Fin (m+1)) K) (wire V K)))
      (finish g t X D Y Q W U B m) (overall R C (act F Δ R) (act F Δ C) m) := by
  let J := Final X D Y Q W U B m × V × V × U
  let f (z : J) := ((z.1.1.1.2.1,substitute z.1.1.1.2.2.1 z.1.1.2 z.2.2.2),
    (z.1.1.1.1,z.1.1.1.2.2.1),(z.2.1,z.2.2.1))
  let a (z : J) := F (z.1.1.2 z.1.1.1.1).1.1 z.2.1 z.1.2.1
  let b (z : J) := Δ (z.1.1.2 z.1.1.1.2.2.1).1.2.2.2
    (z.1.2.2,z.1.1.1.2.2.2) z.2.2
  refine contract (N:=(Board.atom A V).prod (Board.atom (T g) (V × U))) (f:=f)
    (g:=fun z => a z * b z) ?_
    (Board.Pure.mul (Board.At.pure (s:=A) ?_) (Board.At.pure (s:=T g) ?_)) ?_
  · intro s x y h
    refine ⟨⟨h.1.1.1.2.1,?_⟩,⟨h.1.1.1.1,h.1.1.1.2.2.1⟩,h.2.1,
      fun e => congrArg Prod.fst (h.2.2 e)⟩
    intro l
    have u := h.1.1.2 l
    have hu (j : Fin (m+1)) (r : Fin (m+1) → Index X D Y Q W U) (v : U) :
        substitute j r v l = ( (r l).1, (r l).2.1,(r l).2.2.1,
          if l = j then v else (r l).2.2.2) := by
      unfold substitute
      split <;> rfl
    dsimp only [f]
    rw [hu,hu]
    refine ⟨u.1,u.2.1,u.2.2.1,fun e => ?_⟩
    simp only [h.2.2 e,h.1.1.1.2.2.1 e,u.2.2.2 e]
  · intro _ _ h
    simp only [a,h.1.1.1.1 rfl,h.2.1 rfl,h.1.2.1 rfl]
    exact congrArg (fun x => F x _ _) ((h.1.1.2 _).1.1 rfl)
  · intro _ _ h
    simp only [b,h.1.1.1.2.2.1 rfl,h.1.2.2 rfl,h.1.1.1.2.2.2 rfl,h.2.2 rfl]
    exact congrArg (fun x => Δ x _ _) ((h.1.1.2 _).1.2.2.2 rfl)
  · intro z
    simp only [tmul_apply,f,a,b,wire,overall]
    by_cases h : z.1.1.1 = z.1.1.2.2.1
    · rw [← h]
      rw [Fintype.sum_prod_type_right]
      simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      split
      · rename_i he
        rw [act,Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [he,match_at,replaced _ z.1,others]
        simp only [chosen,tested,keep]
        ring
      · rename_i he
        rw [act,Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [mismatch R C _ _ he,replaced _ z.1,others]
        simp only [chosen,tested,keep]
        ring
    simp [h]
variable {p e : ℕ} [Fact p.Prime] {ω c : ℝ} [Finite B]

lemma bound (F : X → Matrix V B (ZMod p)) (Δ : Reader Y B W V U (ZMod p))
    {R C : Index X D Y Q W U → ZMod p}
    (hc : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) (m+1)) (word R C (m+1)) c) :
    Fits p ω e (pads g t) (finish g t X D Y Q W U B m) (overall R C (act F Δ R) (act F Δ C) m)
      (c+(dist A (T g)*log (↑m+1) + dist A (T g)*log (Nat.card V))) := by
  have h := (hc.product ((Lift.line ready.geom A (T g) (Fin (m+1))).product (Lift.line ready.geom A (T g) V))).move
    (apply_test F Δ R C)
  simpa only [Nat.card_fin,Nat.cast_add,Nat.cast_one] using h

end
end WordAction
