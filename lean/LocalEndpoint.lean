import ClosedBounds

/- One distinguished input leg. An arbitrary family of matrices can
be applied at the left endpoint jointly with one end of the wire. -/
set_option autoImplicit false
set_option maxHeartbeats 760000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z R P : Type} [Fintype I] [Finite Z] [Fintype R] [Fintype P]
    {H : Book S} {p : ℕ} {ρ h : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b z : S}

abbrev atSite (s : S) (I : Type) (C : Board S Z) := (Board.atom s I).prod C
abbrev wired (z a b : S) (I R : Type) (C : Board S Z) :=
  atSite z I (C.prod (Board.wire a b R))

def spread (x : I × Z → ℤ) (A : I → I → R → R → ℤ) (u : I × Z × R × R) : ℤ :=
  ∑ j, x (j,u.2.1) * A u.1 j u.2.2.1 u.2.2.2

def gram (L : I → R → P → ℤ) (i j : I) (r s : R) := ∑ t, L i r t * L j s t
def turn (A : I → I → R → R → ℤ) (i j : I) (r s : R) := A i j s r

lemma Tight.left (hx : Tight H p ρ F (atSite a I C) x h)
    (b : S) (A : I → I → R → R → ℤ) :
    Tight H p ρ F (wired a a b I R C) (spread x A) (h + H.cost a b R) := by
  have hw := (Plain.wire H p ρ a b R).close F
  refine (hx.product hw).move ?_
  let M := (wired a a b I R C).prod (Board.atom a (I × R))
  let f : (I × Z × R × R) × (I × R) → (I × Z) × (R × R) :=
    fun u => ((u.2.1,u.1.2.1),u.2.2,u.1.2.2.2)
  let v : (I × Z × R × R) × (I × R) → ℤ :=
    fun u => A u.1.1 u.2.1 u.1.2.2.1 u.2.2
  have hf : M.Local ((atSite a I C).prod (Board.wire a b R)) f :=
    fun _ _ _ h => ⟨⟨fun e => congrArg (@Prod.fst I R) (h.2 e),h.1.2.1⟩,
      fun e => congrArg (@Prod.snd I R) (h.2 e),h.1.2.2.2⟩
  have hv : M.At a v := by
    intro u w e
    dsimp only [v]
    rw [e.1.1 rfl,e.2 rfl,e.1.2.2.1 rfl]
  convert Board.res_pull_contract (tmul x (wire R ℤ)) hf hv.pure using 1
  ext u
  simp [f,v,spread,wire,Fintype.sum_prod_type,mul_ite,ite_mul]


lemma Tight.reverse_ends {y : I × Z × R × R → ℤ}
    (hy : Tight H p ρ F (wired z a b I R C) y h) :
    Tight H p ρ F (wired z b a I R C) (fun u => y (u.1,u.2.1,u.2.2.2,u.2.2.1)) h :=
  hy.pull (f:=fun u => (u.1,u.2.1,u.2.2.2,u.2.2.1))
    (fun _ _ _ e => ⟨e.1,e.2.1,e.2.2.2,e.2.2.1⟩) (fun _ => rfl)


end
end Ledger
