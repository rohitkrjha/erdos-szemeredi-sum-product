import EndpointPrice

/- Transmission of a single local coordinate by a wire. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable {s t z : S}

lemma relocate [Finite X] [Nonempty X] (P : Board R X) (u : X → ℤ)
    {f g : R → S} (r : R) (h : ∀ i ∈ P.supp, i ≠ r → f i = g i) :
    ((P.map f).prod (wire (f r) (g r) X)).Res
      (tmul u (Ledger.wire X ℤ)) (P.map g) u := by
  let := Fintype.ofFinite X
  let a := Classical.arbitrary X
  let Y := (P.map g).prod (atom (f r) X)
  let L : X × X → X × X × X := fun w =>
    (P.replace r w.1 w.2, w.2, P.replace r a w.1)
  have hl : Y.Local ((P.map f).prod (wire (f r) (g r) X)) L := by
    intro s w z hw
    refine ⟨fun i hi => ?_,hw.2,fun he => P.get_eq r a _ _ (hw.1 r he.symm)⟩
    by_cases e : i = r
    · subst i
      change P.rel r (P.replace r w.1 w.2) (P.replace r z.1 z.2)
      rw [hw.2 hi.symm]
      exact P.trans (P.part ..) (P.symm (P.part ..))
    by_cases k : i ∈ P.supp
    · have hh := hw.1 i ((h i k e).symm.trans hi)
      exact P.trans (P.rest e _ _) (P.trans hh (P.symm (P.rest e _ _)))
    exact P.outside k _ _
  have t := res_pull_contract (tmul u (Ledger.wire X ℤ)) hl (Y.pure_const 1)
  have k (x : X) : P.replace r x (P.replace r a x) = x :=
    replace_eq (P.symm (P.part ..))
  simp only [tmul_apply,L,Ledger.wire,mul_one,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,k] at t
  exact t

end
end Ledger.Board
