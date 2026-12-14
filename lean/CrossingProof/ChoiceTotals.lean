import CrossingProof.ChoiceBijection

/- Chapter 8. §8.4. Each charge is assigned to the distinguished vertex once. The new contraction is a product of the chosen local tables summed over the same exterior data. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck.Catalog

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}
variable {E : Type} (C : L.Catalog E)

lemma charge_cases (t : C.Tag) (v : (C.win t).V) :
    C.output.charge ⟨t,v⟩ = C.charge t.1 t.2 ∨ C.output.charge ⟨t,v⟩ = 0 := by
  dsimp only [output]
  split
  · exact Or.inl rfl
  exact Or.inr rfl

lemma cost_tag (t : C.Tag) :
    C.output.cost (Zipper.rows C.win t) = C.charge t.1 t.2 := by
  let _ := Fintype.ofFinite (C.win t).V
  erw [Knit.cost,Zipper.rows,Multiset.map_tab,Multiset.sum_tab]
  dsimp only [output]
  rw [Fintype.sum_eq_single ofNonempty]
  · exact ite_eq_left rfl
  exact fun _ h => ite_eq_right h

variable {c : L.Cfg x} (P : L.Exhibit c)

lemma size (j : C.Choices P) : (C.expand P j).rows.card = ∑ i, (C.alt (P.d i) (j i)).size := by
  change (C.after (C.tags P j)).card = _
  rw [after,tags,Multiset.card_bind,Multiset.map_tab,Multiset.sum_tab]
  exact Finset.sum_congr rfl fun i _ => Multiset.card_tab _

lemma mass (q : ℕ) (j : C.Choices P) :
    C.output.mass q (C.expand P j).rows = ∑ i, (C.alt (P.d i) (j i)).mass q := by
  change C.output.mass q (C.after (C.tags P j)) = _
  erw [after,tags,Knit.mass_bind,Multiset.map_tab,Multiset.sum_tab]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Knit.mass,Zipper.rows,Multiset.map_tab]
  rfl

lemma cost (j : C.Choices P) :
    C.output.cost (C.expand P j).rows = ∑ i, C.charge (P.d i) (j i) := by
  change C.output.cost (C.after (C.tags P j)) = _
  erw [after,tags,Knit.cost_bind,Multiset.map_tab,Multiset.sum_tab]
  exact Finset.sum_congr rfl fun i _ => C.cost_tag _

lemma weight {l : ℕ} (h : ∀ d j v, ((C.alt d j).rule v).Small l) (j : C.Choices P) :
    C.output.weight (C.expand P j) =
      ∑ y : P.Data l, ∏ i, (C.alt (P.d i) (j i)).value (y.get i) :=
  deck_factor (Zipper.windows C.win (C.tag P j)) P.inv C.output _
    (Zipper.tab_present ..) (Zipper.matches_glue C.win C.edge (C.tag P j) P.inv P.fits)
    (fun v => h (P.d v.1) (j v.1) v.2)

end SumProductProof.Grammar.CutDeck.Catalog

end

