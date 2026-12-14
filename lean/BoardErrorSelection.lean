import BoardWireBudget
import BoardSelectedPosition

/- For a fixed test location there are two contributions.
Leaving the mark free in the second contribution saves an
extra sum over word positions. -/
set_option autoImplicit false
set_option maxHeartbeats 940000
namespace ErrorSelection
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open SelectedPosition MarkedWords WordDeletion ListArrays FourSites Placement
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}
variable [CommRing K] [NeZero m] [Finite X] [Finite D] [Finite Y]
    [Finite Q] [Finite W] [Finite U] [Finite B]

def hit (R : Index X D Y Q W U → K) (E : PacketAction.Result X D Y Q W B → K)
    (j : Fin (m+1)) (x : Final X D Y Q W U B m) :=
  if x.1.1.1 = j ∧ x.1.1.2.2.1 = j ∧ x.1.1.2.1 = j then
    E (chosen j x) * tpow R m (drop j x.1.2)
  else 0

def rest (R C : Index X D Y Q W U → K) (P : PacketAction.Result X D Y Q W B → K)
    (j : Fin (m+1)) (x : Final X D Y Q W U B m) :=
  if x.1.1.1 = j ∧ x.1.1.2.2.1 = j ∧ x.1.1.2.1 ≠ j then
    P (chosen j x) * word R C m (smaller j x.1.1.2.1,drop j x.1.2)
  else 0

variable (R C : Index X D Y Q W U → K) (P E : PacketAction.Result X D Y Q W B → K)

omit [Finite X] [Finite D] [Finite Y] [Finite Q] [Finite W] [Finite U] [Finite B] in
omit F in
lemma decomp :
    overall R C P E m = ∑ j : Fin (m+1), (hit R E j + rest R C P j) := by
  funext x
  rw [Finset.sum_apply,Finset.sum_eq_single_of_mem x.1.1.1 (Finset.mem_univ _)]
  · by_cases h : x.1.1.1 = x.1.1.2.2.1
    · by_cases h' : x.1.1.2.1 = x.1.1.1 <;>
        simp [overall,hit,rest,h.symm,h']
    simp [overall,hit,rest,h,Ne.symm h]
  intro j _ hj
  simp [hit,rest,Ne.symm hj]

omit [NeZero m] in
lemma single (j : Fin (m+1)) :
    ((PacketAction.disp g t X D Y Q W B).prod ((layout g t X D Y Q W U).pow m)).Res
      (tmul E (tpow R m)) (finish g t X D Y Q W U B m) (hit R E j) := by
  refine pull (f:=fun x => (chosen j x,drop j x.1.2))
    (g:=fun x => ((if x.1.1.1 = j then 1 else 0) * (if x.1.1.2.2.1 = j then 1 else 0)) *
      (if x.1.1.2.1 = j then 1 else 0)) ?_
    (Board.Pure.mul (Board.Pure.mul (Board.At.pure (s:=A) ?_)
      (Board.At.pure (s:=T g) ?_)) (Board.At.pure (s:=M t) ?_)) ?_
  · intro s _ _ h
    have e := h.1.2 j
    exact ⟨⟨⟨e.1,e.2.1,e.2.2.1,h.1.1.2.2.2⟩,h.2⟩,fun k => h.1.2 (j.succAbove k)⟩
  · intro _ _ h; simp only [h.1.1.1 rfl]
  · intro _ _ h; simp only [h.1.1.2.2.1 rfl]
  · intro _ _ h; simp only [h.1.1.2.1 rfl]
  · intro x
    simp only [hit,tmul_apply,ite_and]
    split_ifs <;> simp
lemma other (j : Fin (m+1)) :
    ((PacketAction.disp g t X D Y Q W B).prod (marked (M t) (layout g t X D Y Q W U) m)).Res
      (tmul P (word R C m)) (finish g t X D Y Q W U B m) (rest R C P j) := by
  refine pull (f:=fun x => (chosen j x,smaller j x.1.1.2.1,drop j x.1.2))
    (g:=fun x => ((if x.1.1.1 = j then 1 else 0) * (if x.1.1.2.2.1 = j then 1 else 0)) *
      (if x.1.1.2.1 ≠ j then 1 else 0)) ?_
    (Board.Pure.mul (Board.Pure.mul (Board.At.pure (s:=A) ?_)
      (Board.At.pure (s:=T g) ?_)) (Board.At.pure (s:=M t) ?_)) ?_
  · intro s _ _ h
    have e := h.1.2 j
    exact ⟨⟨⟨e.1,e.2.1,e.2.2.1,h.1.1.2.2.2⟩,h.2⟩,fun a => congrArg (smaller j) (h.1.1.2.1 a),fun k => h.1.2 (j.succAbove k)⟩
  · intro _ _ h; simp only [h.1.1.1 rfl]
  · intro _ _ h; simp only [h.1.1.2.2.1 rfl]
  · intro _ _ h; simp only [h.1.1.2.1 rfl]
  · intro x
    simp only [rest,tmul_apply,ite_and]
    split_ifs <;> simp
variable {p e : ℕ} [Fact p.Prime] {ω c d : ℝ}

lemma bound {R C : Index X D Y Q W U → ZMod p}
    {P E : PacketAction.Result X D Y Q W B → ZMod p}
    (hp : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B) P c)
    (he : Fits p ω e (pads g t) (PacketAction.disp g t X D Y Q W B) E c)
    (hu : Fits p ω e (pads g t) ((layout g t X D Y Q W U).pow m) (tpow R m) d)
    (hv : Fits p ω e (pads g t) (marked (M t) (layout g t X D Y Q W U) m) (word R C m) d) :
    Fits p ω e (pads g t) (finish g t X D Y Q W U B m) (overall R C P E m)
      (c+d+width (pads g t)*log 2 + width (pads g t)*log (↑m+1)) := by
  rw [decomp,show (m:ℝ)+1 = Fintype.card (Fin (m+1)) by simp]
  refine Lift.sum Placement.nonempty (last_support.trans (show ↑(sites g t) ⊆ (pads g t : Set Plane) from larger)) (withinSet.inside _) fun j => ?_
  exact ((he.product hu).move (single R E j)).add
    ((hp.product hv).move (other R C P j)) Placement.nonempty (last_support.trans (show ↑(sites g t) ⊆ (pads g t : Set Plane) from larger)) (withinSet.inside _)

end
end ErrorSelection
