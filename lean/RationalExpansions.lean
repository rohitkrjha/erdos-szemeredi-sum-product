import BinaryResources

/- Exact expansions over the rationals. The local maps in a summand have no size or integrality constraint. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R X Y I J : Type} {P : Board S X} {Q : Board S Y}
    {f : X → ℚ} {g : Y → ℚ} {A B C D : Menu S} {x y : Tile S} {r s : ℝ}

def Built (A : Menu S) (P : Board S X) (f : X → ℚ) : Prop :=
  ∃ U : Pack S, Tile.make U ∈ A.val ∧ U.B.Res U.rat P f

def Expansion (A : Menu S) (P : Board S X) (f : X → ℚ) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → X → ℚ),
    (Fintype.card I:ℝ) ≤ r ∧ (∀ i, Built A P (v i)) ∧ f = ∑ i, v i

namespace Built

lemma pack {U : Pack S} : Built A U.B U.rat ↔ Menu.Gives A (Tile.make U) := by
  constructor
  · rintro ⟨V,k,h⟩
    exact ⟨Tile.make V,k,h⟩
  rintro ⟨y,k,h⟩
  refine ⟨y.read,by simpa using k,?_⟩
  change Tile.make U ≤ Tile.make y.read
  simpa using h

lemma post [Finite X] (h : Built A P f) (k : P.Res f Q g) : Built A Q g := by
  obtain ⟨U,u,w⟩ := h
  exact ⟨U,u,w.trans k⟩

lemma mul (h : Built A P f) (k : Built B Q g) :
    Built (A*B) (P.prod Q) (tmul f g) := by
  obtain ⟨U,u,w⟩ := h
  obtain ⟨V,v,z⟩ := k
  exact ⟨U.pair V,Menu.mem_mul.mpr ⟨_,u,_,v,rfl⟩,by rw [Pack.rat_pair];exact w.tmul z⟩

lemma up (h : Built A P f) (k : Menu.Refines A B) : Built B P f := by
  obtain ⟨U,u,w⟩ := h
  exact (pack.mpr (k _ u)).post w

lemma send (h : Built A P f) (φ : S → R) : Built (Menu.send φ A) (P.map φ) f := by
  obtain ⟨U,u,w⟩ := h
  exact ⟨U.send φ,Finset.mem_image.mpr ⟨_,u,rfl⟩,w.forward φ⟩

lemma pure (A : Menu S) (h : P.Pure f) : Built A P f := by
  have k := (pack (U:=Pack.idle S)).mpr (Menu.Gives.minimum A)
  have l := Board.res_pull_mul (B:=(Pack.idle S).B) (Pack.idle S).rat
    (f:=fun _ : X => ()) (fun _ _ _ _ => trivial) h
  have e : f = fun a => (Pack.idle S).rat () * f a := by
    ext a
    change f a = ((1:ℤ):ℚ) * _
    simp
  apply k.post
  rw [e]
  exact l

lemma scale [Finite X] (h : Built A P f) (c : ℚ) :
    Built A P (fun i => c * f i) := by
  have k := Board.res_pull_mul f (f:=id) (B:=P) (fun _ _ _ h => h) (P.pure_const c)
  simpa only [id,mul_comm _ c] using h.post k

lemma zero (A : Menu S) (P : Board S X) : Built A P 0 := pure _ (P.pure_const 0)

end Built

end
end Ledger
