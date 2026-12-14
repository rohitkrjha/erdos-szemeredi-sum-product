import EndpointPrice

/- Attaching a site to a common label costs at most one wire. -/
set_option autoImplicit false
set_option maxHeartbeats 680000
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable {s t z : S}

def more {J : Type} (u : J → S) (t : S) : Option J → S
  | none => t
  | some j => u j

lemma more_image (u : J → S) (t : S) :
    Set.range (more u t) = insert t (Set.range u) := by
  ext x
  constructor
  · rintro ⟨_|j,rfl⟩
    · exact Or.inl rfl
    exact Or.inr ⟨_,rfl⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨none,rfl⟩
  exact ⟨some j,rfl⟩

lemma Tile.attach [Finite J] (u : J → S) (j : J) (t : S)
    (X : Type) [Finite X] [Nonempty X] :
    Tile.diag (more u t) X ≤ Tile.diag u X * Tile.edge (u j) t X := by
  apply Tile.make_le.mpr
  unfold Pack.Takes
  rw [Pack.rat_pair,Pack.diag_rat,Pack.diag_rat]
  let f (w : Option J → X) := (fun i => w (some i),w (some j),w none)
  have h : (Board.shared (more u t) X).Local
      ((Board.shared u X).prod (Board.wire (u j) t X)) f := by
    intro s w z k
    exact ⟨fun i he => k (some i) he,k (some j),k none⟩
  have e : shared (Option J) X ℚ = fun w =>
      tmul (shared J X ℚ) (Pack.line (u j) t X).rat (f w) := by
    ext w
    change shared (Option J) X ℚ w =
      shared J X ℚ (fun i => w (some i)) * ((wire X ℤ (w (some j),w none) : ℤ) : ℚ)
    have iff : (∀ i k, w i = w k) ↔
        (∀ i k, w (some i) = w (some k)) ∧ w (some j) = w none := by
      refine ⟨fun g => ⟨fun _ _ => g _ _,g _ _⟩,fun ⟨a,b⟩ i k => ?_⟩
      cases i <;> cases k
      · rfl
      · exact b.symm.trans (a _ _)
      · exact (a _ _).trans b
      · exact a _ _
    simp only [shared,wire,iff]
    split_ifs <;> norm_num1 <;> tauto
  rw [e]
  exact Board.res_pull _ h

lemma Tariff.attach (p : Tariff S) {D : Finset S} (hs : s ∈ D) (t : S) :
    p.width (insert t D) ≤ p.width D + p.gap t s := by
  let u : ↥D → S := Subtype.val
  let j : ↥D := ⟨s,hs⟩
  let : Nonempty ↥D := ⟨j⟩
  have e : Set.range u = ↑D := Subtype.range_val
  have w : Set.range (more u t) = ↑(insert t D) := by rw [more_image,e,Finset.coe_insert]
  have g := p.tile_mono (Tile.attach u j t (Fin 2))
  rw [p.tile_mul,p.diag_width w,p.diag_width e,p.edge_cost,p.gap_swap (u j),← add_mul] at g
  simp only [Nat.card_fin,Nat.cast_ofNat] at g
  exact le_of_mul_le_mul_right g (Real.log_pos (by norm_num))

end
end Ledger
