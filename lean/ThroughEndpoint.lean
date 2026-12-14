import LocalEndpoint

/- Transmit the input and its wire through the new site. Both matrix
actions are integral and the old and new sites may coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 895000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z R P : Type} [Fintype I] [Finite Z] [Fintype R] [Fintype P]
    {H : Book S} {p : ℕ} {ρ h : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b z : S}

lemma Tight.send (hx : Tight H p ρ F (atSite b I C) x h)
    (a z : S) (L : I → R → P → ℤ) :
    Tight H p ρ F (wired z a b I R C) (spread x (gram L))
      (h + (H.cost a z R + H.cost z b P)) := by
  have hw := ((Plain.wire H p ρ a z R).product (Plain.wire H p ρ z b P)).close F
  refine (hx.product hw).move ?_
  let E := (Board.atom b (I × P)).prod (Board.atom z (R × P))
  let M := (wired z a b I R C).prod E
  let f : (I × Z × R × R) × (I × P) × R × P → (I × Z) × (R × R) × (P × P) :=
    fun u => ((u.2.1.1,u.1.2.1),(u.1.2.2.1,u.2.2.1),u.2.2.2,u.2.1.2)
  let v : (I × Z × R × R) × (I × P) × R × P → ℤ :=
    fun u => L u.1.1 u.2.2.1 u.2.2.2
  let w : (I × Z × R × R) × (I × P) × R × P → ℤ :=
    fun u => L u.2.1.1 u.1.2.2.2 u.2.1.2
  have hf : M.Local ((atSite b I C).prod ((Board.wire a z R).prod (Board.wire z b P))) f :=
    fun _ _ _ e => ⟨⟨fun h => congrArg (@Prod.fst I P) (e.2.1 h),e.1.2.1⟩,
      ⟨e.1.2.2.1,fun h => congrArg (@Prod.fst R P) (e.2.2 h)⟩,
      fun h => congrArg (@Prod.snd R P) (e.2.2 h),fun h => congrArg (@Prod.snd I P) (e.2.1 h)⟩
  have hv : M.At z v := by
    intro u u' e
    dsimp only [v]
    rw [e.1.1 rfl,e.2.2 rfl]
  have hw' : M.At b w := by
    intro u u' e
    dsimp only [w]
    rw [e.2.1 rfl,e.1.2.2.2 rfl]
  convert Board.res_pull_contract (tmul x (tmul (wire R ℤ) (wire P ℤ)))
    hf (hv.pure.mul hw'.pure) using 1
  ext u
  simp [f,v,w,spread,gram,wire,Fintype.sum_prod_type,mul_ite,ite_mul,Finset.mul_sum]


end
end Ledger
