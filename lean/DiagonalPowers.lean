import DiagonalTiles

/- Changes of label set and tensor powers of a diagonal. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger.Tile
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y J L I K : Type} {B : Board S X} {C : Board S Y}
    {u : J → S}

variable [Finite J] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

lemma diag_eq (e : X ≃ Y) (u : J → S) : diag u X = diag u Y := by
  apply make_eq.mpr
  refine ⟨Equiv.arrowCongr (Equiv.refl _) e,?_,?_⟩
  · intro s w z
    change (∀ i, s = u i → w i = z i) ↔ (∀ i, s = u i → e (w i) = e (z i))
    simp only [e.injective.eq_iff]
  intro w
  change shared J X ℤ w = shared J Y ℤ (fun i => e (w i))
  simp only [shared,e.injective.eq_iff]

lemma diag_power (u : J → S) (X : Type) [Finite X] [Nonempty X] (n : ℕ) :
    diag u X ^ n = diag u (Fin n → X) := by
  induction n with
  | zero =>
    apply make_eq.mpr
    refine ⟨Equiv.ofUnique Unit (J → Fin 0 → X),fun s w z => ?_,fun w => ?_⟩
    · exact ⟨fun _ => by rw [@Subsingleton.elim Unit _ w z],fun _ => trivial⟩
    · change 1 = shared J (Fin 0 → X) ℤ _
      simp only [shared]
      split
      · rfl
      next h => exact (h (fun i j => Subsingleton.elim _ _)).elim
  | succ n ih =>
    rw [pow_succ',ih,diag_pair]
    exact diag_eq (Fin.consEquiv (fun _ => X)) u

lemma diag_label_le (u : J → S) (h : Nat.card X ≤ Nat.card Y) :
    diag u X ≤ diag u Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [Nat.card_eq_fintype_card] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  apply make_le.mpr
  unfold Pack.Takes
  rw [Pack.diag_rat,Pack.diag_rat]
  let v : (J → X) → (J → Y) := fun w i => e (w i)
  have t : (Board.shared u X).Local (Board.shared u Y) v :=
    fun _ _ _ hx i hi => congrArg e (hx i hi)
  have k : shared J X ℚ = fun w => shared J Y ℚ (v w) := by
    ext w
    simp [shared,v,e.injective.eq_iff]
  rw [k]
  exact Board.res_pull _ t

end
end Ledger.Tile
