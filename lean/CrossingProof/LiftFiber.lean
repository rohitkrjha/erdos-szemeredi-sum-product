import CrossingProof.Projection

/- Chapter 8. §8.4. Over a fixed configuration the choices of omitted data are exactly the matching lifts of any single presentation. No choice of vertex ordering occurs in this multiplicity. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof.Knit.Proj

variable {b : ℕ} {D V : Type} {U L : Knit b D} (p : U.Proj L) {x : Fin b → Bool}

variable [Finite V] (c : L.Cfg x) {f : V → L.R} (hf : Multiset.tab f = c.rows)
  {G : Map V} (hm : G.Match (onPorts L.sock f))
include hm hf

lemma matched_iff (g : V → U.R) (hg : ∀ v, p.forget (g v) = f v) :
    U.Valid x (Multiset.tab g) ↔ G.Match (onPorts U.sock g) := by
  rw [p.valid_iff,Multiset.map_tab,funext hg,hf,and_iff_left c.valid,bal_tab]
  refine ⟨?_,fun h => ⟨G,h⟩⟩
  rintro ⟨H,h⟩
  have a := p.matches_of h
  rw [funext hg] at a
  rwa [hm.unique a (c.valid.sock_inj hf)]

lemma equiv_fiber :
    ∃ e : {g : V → U.R // (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)} ≃
        {u : U.Cfg x // p.cfg u = c}, ∀ g, (e g).1.rows = Multiset.tab g.1 := by
  let F := {g : V → U.R // (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)}
  let A (g : F) : U.Cfg x := ⟨_,(p.matched_iff c hf hm g.val g.2.1).mpr g.2.2⟩
  have proj (g : F) : p.cfg (A g) = c := by
    apply Cfg.ext
    change (Multiset.tab g.val).map p.forget = _
    rw [Multiset.map_tab,funext g.2.1,hf]
  let lift (g : F) : {u : U.Cfg x // p.cfg u = c} := ⟨A g,proj g⟩
  have inj : Function.Injective lift := by
    intro g k h
    exact Subtype.ext (Multiset.tab_ext (c.valid.inj hf) g.2.1 k.2.1
      (congrArg (fun u => (Subtype.val u).rows) h))
  have onto : Function.Surjective lift := by
    rintro ⟨u,hu⟩
    have ep : u.rows.map p.forget = Multiset.tab f := (congrArg Cfg.rows hu).trans hf.symm
    obtain ⟨g,eq,pg⟩ := Multiset.exists_tab_of_map_eq ep
    have v : U.Valid x (Multiset.tab g) := eq.symm ▸ u.valid
    exact ⟨⟨g,pg,(p.matched_iff c hf hm _ pg).mp v⟩,Subtype.ext (Cfg.ext eq)⟩
  exact ⟨Equiv.ofBijective lift ⟨inj,onto⟩,fun _ => rfl⟩

end SumProductProof.Knit.Proj

end

