import BoardListArrays

/- A left inverse recovers an identity using only its row site.
A stack with a single usable tag thus gives a full column wire. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace ReadColumns
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open ListArrays Placement FourSites
variable {D Y X U W Q K : Type} [CommSemiring K] [Fintype U] [DecidableEq W] [Finite W]

lemma read (a b : Plane) {S : Matrix U W K}
    {C : Matrix W U K} (h : C * S = 1) :
    ((Board.atom a W).prod (Board.atom b U)).Res (fun z => S z.2 z.1)
      (Board.wire a b W) (wire W K) := by
  refine contract (N:=Board.atom b U) (f:=fun z => (z.1.1,z.2))
    (g:=fun z => C z.1.2 z.2) ?_ (Board.At.pure (s:=b) ?_) ?_
  · exact fun _ _ _ h => ⟨h.1.1,h.2⟩
  · exact fun _ _ h => congrArg₂ (fun r u => C r u) (h.1.2 rfl) (h.2 rfl)
  · rintro ⟨i,j⟩
    have he := congrArg (fun A => A j i) h
    rw [Matrix.mul_apply,Matrix.one_apply] at he
    by_cases hij : i = j
    · subst j;simpa [wire,mul_comm] using he.symm
    simpa [wire,hij,Ne.symm hij,mul_comm] using he.symm

variable [Finite X] [Finite D] [Finite Y] [Finite Q] {x : D → X} {y : D → Y}
    {R : Q → Matrix D D K} {S : Q → Matrix U W K}

lemma take (g t : ℝ) (i : Q) {C : Matrix W U K} (hi : C * S i = 1) :
    (layout g t X D Y Q W U).Res (pile x y R S)
      ((board g t X D Y).prod (Board.wire (M t) (T g) W))
        (tmul (tile x y (R i)) (wire W K)) := by
  let f (z : Tile X D Y × W × U) := (z.1,i,z.2)
  have h : ((board g t X D Y).prod ((Board.atom (M t) W).prod (Board.atom (T g) U))).Local
      (layout g t X D Y Q W U) f :=
    fun _ _ _ e => ⟨e.1,fun _ => rfl,e.2⟩
  exact (Board.res_pull _ h).trans
    ((Board.res_refl _ (tile x y (R i))).tmul (read _ _ hi))

end
end ReadColumns
