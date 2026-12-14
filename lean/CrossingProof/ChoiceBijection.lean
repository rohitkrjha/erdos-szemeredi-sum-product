import CrossingProof.NewAssembly

/- Chapter 8. §8.4. A tuple of choices over the old parts is equivalent to a new assembly with that structural predecessor. Indices remain distinct even for equal numerical tables. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck.Catalog

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}
variable {E : Type} (C : L.Catalog E)

variable {c : L.Cfg x} (P : L.Exhibit c)

abbrev Choices := (i : P.I) → C.J (P.d i)
abbrev tag (j : C.Choices P) (i : P.I) : C.Tag := ⟨P.d i,j i⟩
abbrev tags (j : C.Choices P) := Multiset.tab (C.tag P j)

lemma before_tags (j : C.Choices P) : C.before (C.tags P j) = c.rows := by
  rw [before,tags,Multiset.map_tab]
  exact P.rows

def expand (j : C.Choices P) : C.output.Cfg x :=
  ⟨C.after (C.tags P j),(C.valid_after _).mpr ((C.before_tags P j).symm ▸ c.valid)⟩

lemma back_expand (j : C.Choices P) : C.back (C.expand P j) = c := by
  refine Knit.Cfg.ext ?_
  change C.before (C.pack (C.after (C.tags P j))) = _
  rw [C.pack_after,C.before_tags]

lemma lift_choices {I X : Type} [Finite I] {Y : X → Type}
    {m : Multiset (Sigma Y)} {f : I → X} (h : m.map Sigma.fst = Multiset.tab f) :
    ∃ j : ∀ i, Y (f i), Multiset.tab (fun i => (⟨_,j i⟩ : Sigma Y)) = m := by
  obtain ⟨g,rfl,e⟩ := Multiset.exists_tab_of_map_eq h
  cases funext e
  exact ⟨fun i => (g i).2,rfl⟩

lemma surj (u : C.output.Cfg x) (h : C.back u = c) : ∃ j, C.expand P j = u := by
  have a : (C.pack u.rows).map Sigma.fst = Multiset.tab P.d :=
    P.tab_unique (congrArg Knit.Cfg.rows h)
  obtain ⟨j,e⟩ := lift_choices a
  exact ⟨j,Knit.Cfg.ext ((congrArg C.after e).trans (C.after_pack u.valid.bal))⟩

lemma injective : Injective (C.expand P) := by
  intro i j e
  have a : C.tags P i = C.tags P j := by
    have h := congrArg (fun u => C.pack u.rows) e
    change C.pack (C.after _) = C.pack (C.after _) at h
    rwa [C.pack_after,C.pack_after] at h
  have b : C.tag P i = C.tag P j :=
    Multiset.tab_ext P.inj (p:=Sigma.fst) (fun _ => rfl) (fun _ => rfl) a
  exact funext fun t => eq_of_heq (Sigma.mk.inj (congrFun b t)).2

def equiv : C.Choices P ≃ {u // C.back u = c} := by
  let f (j : C.Choices P) : {u // C.back u = c} := ⟨_,C.back_expand P j⟩
  refine Equiv.ofBijective f ⟨fun _ _ e => C.injective P (congrArg Subtype.val e),?_⟩
  rintro ⟨u,e⟩
  obtain ⟨j,rfl⟩ := C.surj P u e
  exact ⟨j,rfl⟩

lemma equiv_apply (j : C.Choices P) : (C.equiv P j).1 = C.expand P j := rfl

end SumProductProof.Grammar.CutDeck.Catalog

end

