import RationalExpansions

/- Restriction, tensor product, and changes of sites preserve expansion bounds. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Expansion
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R X Y I J : Type} {P : Board S X} {Q : Board S Y}
    {f : X → ℚ} {g : Y → ℚ} {A B C D : Menu S} {x y : Tile S} {r s : ℝ}

lemma single (h : Built A P f) (hr : 1 ≤ r) :
    Expansion A P f r := ⟨Unit,inferInstance,fun _ => f,by simpa using hr,fun _ => h,by simp⟩

lemma bigger (h : Expansion A P f r) (hr : r ≤ s) : Expansion A P f s := by
  obtain ⟨I,H,v,hv,b,e⟩ := h
  exact ⟨I,H,v,hv.trans hr,b,e⟩

lemma up (h : Expansion A P f r) (k : Menu.Refines A B) : Expansion B P f r := by
  obtain ⟨I,H,v,hv,b,e⟩ := h
  exact ⟨I,H,v,hv,fun i => (b i).up k,e⟩

lemma send (h : Expansion A P f r) (φ : S → R) :
    Expansion (Menu.send φ A) (P.map φ) f r := by
  obtain ⟨I,H,v,hv,b,e⟩ := h
  exact ⟨I,H,v,hv,fun i => (b i).send φ,e⟩

lemma post [Finite X] (h : Expansion A P f r) (k : P.Res f Q g) :
    Expansion A Q g r := by
  let := Fintype.ofFinite X
  obtain ⟨I,H,v,hv,b,rfl⟩ := h
  obtain ⟨q,hq,eq⟩ := (Board.res_iff ..).mp k
  refine ⟨I,H,fun i y => ∑ x, v i x * q (x,y),hv,
    fun i => (b i).post ((Board.res_iff ..).mpr ⟨q,hq,fun _ => rfl⟩),?_⟩
  ext y
  simp only [eq,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

lemma mul (h : Expansion A P f r) (k : Expansion B Q g s) :
    Expansion (A*B) (P.prod Q) (tmul f g) (r*s) := by
  obtain ⟨I,H,v,hv,b,rfl⟩ := h
  obtain ⟨J,G,w,hw,c,rfl⟩ := k
  refine ⟨I × J,inferInstance,fun i => tmul (v i.1) (w i.2),?_,fun i => (b _).mul (c _),?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul hv hw (by positivity) ((by positivity : (0:ℝ) ≤ Fintype.card I).trans hv)
  ext p
  simp only [Finset.sum_apply,tmul_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma diag [Finite J] [Nonempty J] [Finite X] [Nonempty X] (u : J → S) (A : Menu S) :
    Expansion A (Board.shared u X) (shared J X ℚ) (Nat.card X) := by
  let := Fintype.ofFinite X
  refine ⟨X,inferInstance,fun i w => if w = (fun _ => i) then 1 else 0,?_,
    fun _ => Built.pure _ (Board.Pure.one _),shared_decomp⟩
  rw [Nat.card_eq_fintype_card]

end
end Ledger.Expansion
