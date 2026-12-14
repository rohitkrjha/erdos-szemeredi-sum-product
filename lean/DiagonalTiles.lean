import SingleTileOrder

/- Full diagonal tables. Repeated sites are permitted. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y J L I K : Type} {B : Board S X} {C : Board S Y}
    {u : J → S}

variable [Finite J] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

def Pack.diag (u : J → S) (X : Type) [Finite X] [Nonempty X] : Pack S :=
  ⟨J → X, Board.shared u X,shared J X ℤ,by
    intro h
    have h' := congrFun h (fun _ => Classical.arbitrary X)
    simp [shared] at h'⟩

def Tile.diag (u : J → S) (X : Type) [Finite X] [Nonempty X] : Tile S :=
  Tile.make (Pack.diag u X)

lemma Pack.diag_rat (u : J → S) (X : Type) [Finite X] [Nonempty X] :
    (Pack.diag u X).rat = shared J X ℚ := by
  ext w
  change ((shared J X ℤ w:ℤ) : ℚ) = _
  simp [shared]

lemma Board.supp_shared (u : J → S) (X : Type) : (Board.shared u X).supp ⊆ Set.range u := by
  rintro s ⟨x,y,h⟩
  by_contra e
  exact h fun i he => False.elim (e ⟨i,he.symm⟩)

namespace Tile
lemma diag_send (u : J → S) (X : Type) [Finite X] [Nonempty X] (f : S → R) :
    send f (diag u X) = diag (f ∘ u) X := by
  apply make_eq.mpr
  refine ⟨Equiv.refl _,fun t x y => ?_,fun _ => rfl⟩
  change (∀ s, f s = t → ∀ i, s = u i → x i = y i) ↔
    (∀ i, t = f (u i) → x i = y i)
  exact ⟨fun h i he => h _ he.symm _ rfl,fun h s hs i he => h i (he ▸ hs.symm)⟩

lemma diag_pair (u : J → S) (X Y : Type) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] :
    diag u X * diag u Y = diag u (X × Y) := by
  apply make_eq.mpr
  let e : (J → X) × (J → Y) ≃ (J → X × Y) :=
    ⟨fun w i => (w.1 i,w.2 i),fun w => (fun i => (w i).1,fun i => (w i).2),
      fun _ => rfl,fun _ => rfl⟩
  refine ⟨e,?_,?_⟩
  · intro s w z
    change ((∀ i, s = u i → w.1 i = z.1 i) ∧ (∀ i, s = u i → w.2 i = z.2 i)) ↔
      ∀ i, s = u i → (w.1 i,w.2 i) = (z.1 i,z.2 i)
    simp only [Prod.mk.injEq,forall_and]
  intro w
  change shared J X ℤ w.1 * shared J Y ℤ w.2 =
    shared J (X × Y) ℤ (fun i => (w.1 i,w.2 i))
  simp only [shared,Prod.mk.injEq,forall_and]
  split_ifs <;> norm_num1 <;> tauto

end Tile

end
end Ledger
