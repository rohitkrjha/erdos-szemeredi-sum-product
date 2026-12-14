import CrossingProof.NumericalLayer

/- Chapter 8. §8.4. The signed weight over a structural configuration is precisely the numerical contraction on its underlying panel. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof.Deck

variable {b : ℕ} {D V : Type} {x : Fin b → Bool} (L : Deck b D)

lemma states_of {Y : L.R → Type} {f : V → L.R} (g : V → Sigma Y)
    (h : ∀ v, (g v).1 = f v) : ∃ s : ∀ v, Y (f v), (fun v => (⟨_,s v⟩ : Sigma Y)) = g := by
  cases funext h
  exact ⟨fun v => (g v).2,rfl⟩

lemma weight_eq [Finite V] (c : L.Cfg x) {f : V → L.R}
    (hf : Multiset.tab f = c.rows) {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    L.weight c =
      ∑ᶠ s : (v : V) → (L.rule (f v)).state,
        if G.Match (LocalRule.messages (fun v => L.rule (f v)) s) then
          ∏ᶠ v, (L.rule (f v)).wt (s v)
        else 0 := by
  let M (s : ∀ v, (L.rule (f v)).state) :=
    G.Match (LocalRule.messages (fun v => L.rule (f v)) s)
  let T := {g : V → L.full.R // (∀ v, L.proj.forget (g v) = f v) ∧ G.Match (onPorts L.full.sock g)}
  let add (s : Subtype M) : T := ⟨fun v => ⟨_,s.val v⟩,fun _ => rfl,L.match_full.mpr ⟨hm,s.2⟩⟩
  have bi : Function.Bijective add := by
    refine ⟨fun a b eq => Subtype.ext (funext fun v => ?_),?_⟩
    · exact eq_of_heq (Sigma.mk.inj (congrFun (congrArg Subtype.val eq) v)).2
    rintro ⟨g,hg,hh⟩
    obtain ⟨s,rfl⟩ := L.states_of (Y:=fun r => (L.rule r).state) (f:=f) g hg
    exact ⟨⟨s,(L.match_full.mp hh).2⟩,rfl⟩
  obtain ⟨e,eq⟩ := L.proj.equiv_fiber c hf hm
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite ((v : V) → (L.rule (f v)).state)
  rw [weight,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,← Finset.sum_filter,
    Finset.sum_subtype (p:=M) _ (by simp [M])]
  symm
  apply Fintype.sum_equiv ((Equiv.ofBijective add bi).trans e)
  intro s
  change _ = L.full.weight (e (add s)).val.rows
  rw [eq, Kit.weight, Multiset.map_tab, Multiset.prod_tab, finprod_eq_prod_of_fintype]
  rfl

end SumProductProof.Deck

end

