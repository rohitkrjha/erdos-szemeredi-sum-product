import CrossingProof.Choices
import CrossingProof.FixedWiring
import CrossingProof.Substitute

/- Chapter 8. §8.4. A balanced output regrouped into chosen parts lifts a valid structural assembly. Substitution and the uniqueness of color matching imply the panel conditions even for the post-replacement records. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck.Catalog

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}
variable {E : Type} (C : L.Catalog E)

variable {V : Type} [Finite V] {G : Map V} {g : V → C.R}

lemma valid_shape (hm : G.Match (onPorts C.sock g)) {I : Type} [Fintype I]
    (f : I → C.Tag) (he : C.after (Multiset.tab f) = Multiset.tab g)
    (hv : L.Valid x (C.before (Multiset.tab f))) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  let d (i : I) := (f i).1
  rw [before,Multiset.map_tab] at hv
  obtain ⟨φ,inv,a⟩ := (inBal_tab _).mp ((bal_flat d).mp hv.bal)
  let P : L.Exhibit ⟨_,hv⟩ := ⟨I,d,rfl,φ,inv,a⟩
  have inj : Injective f := fun _ _ h => P.inj (congrArg Sigma.fst h)
  have m := Zipper.matches_glue C.win C.edge f inv a
  have i := Zipper.injective_sock C.win C.edge f inj P.stubs_inj
  have p := glue_subs (W:=windows d) (B:=Zipper.windows C.win f)
    (fun t => (C.alt (f t).1 (f t).2).subs) P.panel
  exact m.transfer hm ((Zipper.tab_present ..).trans he) i p

lemma sound (ne : Nonempty V) (G : Map V) (g : V → C.R)
    (hm : G.Match (onPorts C.sock g))
    (hr : ((Multiset.tab g).map C.terminal).count (some ⟨0,L.pos⟩) ≤ 1) :
    Injective (onPorts C.sock g) ∧ G.Panel (C.terminal ∘ g) := by
  let p := C.pack (Multiset.tab g)
  have bal := bal_tab.mpr ⟨G,hm⟩
  have e : C.after p = Multiset.tab g := C.after_pack bal
  have a : Bal L.sock (C.before p) := (C.bal_after p).mp (e.symm ▸ bal)
  have r : L.roots (C.before p) ≤ 1 := by
    rw [Knit.roots_obs,← C.obs_after,e,count_observations]
    exact hr
  have s : C.before p ≠ 0 := by
    apply C.old_nonempty
    rw [e,Ne,← Multiset.card_eq_zero,Multiset.card_tab]
    exact Nat.card_pos.ne'
  obtain ⟨y,v,_⟩ := Knit.existsUnique_valid a r s
  obtain ⟨I,_,f,h⟩ := Multiset.exists_tab p
  exact C.valid_shape hm f ((congrArg C.after h).trans e) (h.symm ▸ v)

def output : Deck b E where
  R := C.R
  terminal := C.terminal
  bit := C.bit
  K := Zipper.Key C.win L.K
  sock := C.sock
  pos := L.pos
  sound := C.sound
  charge r := if r.2 = ofNonempty then C.charge r.1.1 r.1.2 else 0
  heat r := (C.alt r.1.1 r.1.2).heat r.2
  rule r := (C.alt r.1.1 r.1.2).rule r.2
  cheap r := (C.alt r.1.1 r.1.2).cheap r.2

lemma valid_after (p : Multiset C.Tag) : C.output.Valid x (C.after p) ↔ L.Valid x (C.before p) := by
  have e : C.output.obs (C.after p) = L.obs (C.before p) := C.obs_after p
  erw [C.output.toKnit.valid_obs,L.toDeck.toKnit.valid_obs,e]
  exact and_congr (C.bal_after p) Iff.rfl

def back (u : C.output.Cfg x) : L.Cfg x :=
  ⟨C.before (C.pack u.rows),(C.valid_after _).mp ((C.after_pack u.valid.bal).symm ▸ u.valid)⟩

end SumProductProof.Grammar.CutDeck.Catalog

end

