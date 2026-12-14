import CrossingProof.FixedPanel
import CrossingProof.RootBits

/- Chapter 8. §8.4. Initial assemblies and matching numerical assignments correspond bijectively, with the underlying state retained even when messages coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 1380000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Init

open Function
variable {b n w u K Z : ℕ} (S : Slab b)
variable (hb : 0 < b) (hs : S.Small n u)

lemma rows_map {x} (c : (kit S hb hs).Cfg x) :
    c.rows.map Sigma.fst = Multiset.tab id := by
  rcases c with ⟨m,h⟩
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,g⟩ := h.exists_match rfl
  exact canonical_of S (h.nonempty rfl) ⟨0,hb⟩ g h.roots.le

abbrev Assignment := (v : S.V) → (S.rule v).state
abbrev tile (a : Assignment S) (v : S.V) : R S := ⟨v,a v⟩
def Good (x : Fin b → Bool) (a : Assignment S) :=
  S.G.Match (LocalRule.messages S.rule a) ∧
    ∀ v i, S.terminal v = some i → S.bit v (a v) = x i

lemma good_iff (x : Fin b → Bool) (a : Assignment S) :
    Good S x a ↔ (kit S hb hs).Valid x (Multiset.tab (tile S a)) := by
  constructor
  · rintro ⟨h,e⟩
    refine ⟨bal_tab.mpr ⟨S.G,fun d => Socket.pair_swap.mpr ⟨socket_match S d,h d⟩⟩,
      Knit.roots_eq_of_panel (G:=S.G) S.panel,Knit.exposes_tab.mpr e⟩
  intro h
  obtain ⟨G,hg⟩ := h.exists_match rfl
  have g : G.Match (onPorts (socket S) id) := fun d => (Socket.pair_swap.mp (hg d)).1
  have eq := g.unique (socket_match S) (socket_inj S)
  subst G
  exact ⟨fun d => (Socket.pair_swap.mp (hg d)).2,Knit.exposes_tab.mp h.exposes⟩

lemma states_of_rows {m : Multiset (R S)} (e : m.map Sigma.fst = Multiset.tab id) :
    ∃ a, Multiset.tab (tile S a) = m := by
  obtain ⟨f,hf,proj⟩ := Multiset.exists_tab_of_map_eq e
  have lift (v) : ∃ z, (⟨v,z⟩ : R S) = f v := by
    have h : (f v).1 = v := proj v
    generalize f v = a at h ⊢
    rcases a with ⟨j,u⟩
    change j = v at h
    subst j
    exact ⟨u,rfl⟩
  choose a ha using lift
  exact ⟨a, (congrArg Multiset.tab (funext ha)).trans hf⟩

def equiv (x : Fin b → Bool) : {a // Good S x a} ≃ (kit S hb hs).Cfg x := by
  let f (a : {a // Good S x a}) : (kit S hb hs).Cfg x := ⟨_,(good_iff S hb hs ..).mp a.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b e
    have g : tile S a = tile S b := Multiset.tab_ext injective_id (p:=Sigma.fst)
      (fun _ => rfl) (fun _ => rfl) (congrArg Knit.Cfg.rows e)
    exact Subtype.ext (funext fun v => eq_of_heq (Sigma.mk.inj (congrFun g v)).2)
  intro c
  obtain ⟨a,h⟩ := states_of_rows S (rows_map S hb hs c)
  have valid : (kit S hb hs).Valid x (Multiset.tab (tile S a)) := h.symm ▸ c.valid
  exact ⟨⟨a,(good_iff S hb hs ..).mpr valid⟩,Knit.Cfg.ext h⟩

end SumProductProof.Grammar.Init

end

