import CrossingProof.PartType
import CrossingProof.RouteBoundary

/- Chapter 8. §8.4. Cut the panel at a part and order its exposed ports by the tree routing from the preceding section. A terminal-free part has a port to the outside by connectedness. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Classical
namespace SumProductProof.Grammar.CutDeck

open Function Window
variable {b : ℕ} {D : Type} {rate cap : ℕ} {x : Fin b → Bool}
variable {L : CutDeck b D rate cap}

lemma realize {V : Type} [Finite V] {f : V → L.R}
    (hv : L.Valid x (Multiset.tab f)) (i : L.Id) (hi : ∃ v, L.part (f v) = i) :
    ∃ d : L.Desc, d.rows = Multiset.tab (fun v : {v // L.part (f v) = i} => f v.1) := by
  obtain ⟨G,m⟩ := hv.exists_match rfl
  have panel := (hv.sound rfl m).2
  have cut := (L.guarantee hv m).2
  let p v := L.part (f v) = i
  let row (v : Subtype p) := f v.val
  let exterior (d : Dart (Subtype p)) := ¬ p (G.flip (d.1,d.2)).1
  have conn : (G.induce p).Preconn := cut.part i
  have fix : ∀ d, exterior d → (G.induce p).flip d = d := G.induce_flip_of_neg p
  obtain ⟨k,leg,inj,ran,lift⟩ := Map.order_boundary conn exterior fix
  obtain ⟨v,hv⟩ := hi
  have inner (u : Subtype p) (h : L.terminal (row u) ≠ none) : p (G.flip (u,0)).1 := by
    rw [panel.stub u.val h]
    exact u.property
  have nozero (h : ∀ u, L.terminal (row u) = none) : 0 < k := by
    by_contra hn
    have all (u : V) : p u := by
      refine (panel.preconn v u).induct (P:=p) hv ?_
      intro y j hy
      by_contra he
      obtain ⟨s,_⟩ := (ran (⟨y,hy⟩,j)).mpr he
      exact hn (Fin.pos s)
    obtain ⟨u,hu,_⟩ := panel.each ⟨0,L.pos⟩
    cases hu.symm.trans (h ⟨u,all u⟩)
  let W : Window b k := {
    V := Subtype p
    finite := inferInstance
    nonempty := ⟨⟨v,hv⟩⟩
    G := G.induce p
    conn := conn
    stub := leg
    inj := inj
    fixed := fun s => fix _ ((ran _).mp (Set.mem_range_self s))
    terminal := L.terminal ∘ row
    term_fixed := by
      intro u h
      rw [G.induce_flip_of_pos _ _ (inner u h)]
      simp [panel.stub u.val h]
    sep := fun u h e => (ran _).mp e (inner u h) }
  have outer (d : Dart (Subtype p)) :
      L.outer (onPorts L.sock row d) ↔ d ∈ Set.range leg := by
    rw [ran]
    refine (L.outer_iff m (d.1.val,d.2)).trans ?_
    change L.part (f d.1.val) ≠ L.part (f (G.flip (d.1.val,d.2)).1) ↔
      L.part (f (G.flip (d.1.val,d.2)).1) ≠ i
    rw [show L.part (f d.1.val) = i from d.1.property]
    exact ne_comm
  have inside : W.Inside (onPorts L.sock row) := by
    intro d h
    have g : p (G.flip (d.1,d.2)).1 := not_not.mp (mt (ran _).mpr h)
    dsimp only [W]
    rw [G.induce_flip_of_pos p d g]
    exact m (d.1.val,d.2)
  obtain ⟨u,g,a⟩ := cut.leader v
  let A : L.Layout := ⟨k,W,row,i,fun u => u.property,
    ⟨⟨u,g.trans hv⟩,a.trans hv⟩,fun _ => rfl,cut.small i,outer,inside,lift,nozero⟩
  exact ⟨⟨_,A,rfl⟩,rfl⟩

lemma cover (c : L.Cfg x) : ∃ p : Multiset L.Desc, flat p = c.rows := by
  rcases c with ⟨r,h⟩
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab r
  let label v := L.part (f v)
  let I := Set.range label
  let _ : Finite I := Set.finite_range label
  choose d hd using fun i : I => realize h i i.2
  let e : (Σ i : I, {v // label v = i.val}) ≃ V := {
    toFun t := t.2.val
    invFun u := ⟨⟨label u,u,rfl⟩,u,rfl⟩
    left_inv := by
      rintro ⟨⟨i,_⟩,⟨u,h⟩⟩
      change label u = i at h
      subst i
      rfl
    right_inv _ := rfl }
  refine ⟨Multiset.tab d,?_⟩
  change _ = Multiset.tab f
  rw [flat,Multiset.bind,Multiset.map_tab,funext hd,← Multiset.tab_reindex e f,
    Multiset.tab_sigma (fun a => f (e a))]
  rfl

end SumProductProof.Grammar.CutDeck

end

