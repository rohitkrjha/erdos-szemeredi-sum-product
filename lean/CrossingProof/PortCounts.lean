import CrossingProof.AssemblyEdges
import CrossingProof.PanelNames

/- Chapter 8. §8.4. Transport the panel and its unique pairing across equivalent record lists. An internal edge with distinct endpoint codes enforces equality of occurrence counts. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

open Function
variable {K X V W I : Type} {b : ℕ}

lemma Map.Match.transfer [Finite V] [Finite W] {G : Map V} {H : Map W}
    {sock : X → Port → Socket K} {f : V → X} {g : W → X}
    (h : G.Match (onPorts sock f)) (a : H.Match (onPorts sock g))
    (e : Multiset.tab f = Multiset.tab g) {terminal : X → Option (Fin b)}
    (inj : Injective (onPorts sock f)) (p : G.Panel (terminal ∘ f)) :
    Injective (onPorts sock g) ∧ H.Panel (terminal ∘ g) := by
  obtain ⟨q,hq⟩ := Multiset.tab_eq_iff.mp e.symm
  have eq : g = f ∘ q := funext hq
  subst g
  have i : Injective (onPorts sock f ∘ onDart q) := inj.comp (q.prodCongr (Equiv.refl Port)).injective
  have he := a.unique (h.rename q.symm) i
  exact ⟨i,he.symm ▸ p.rename q.symm⟩

lemma sockets_count [DecidableEq K] [DecidableEq X] (m : Multiset X)
    {sock : X → Port → Socket K} {x : X} {i : Port}
    (h : ∀ y j, sock y j = sock x i → y = x ∧ j = i) :
    (sockets sock m).count (sock x i) = m.count x := by
  obtain ⟨J,_,f,rfl⟩ := Multiset.exists_tab m
  rw [sockets_tab,Multiset.count_tab,Multiset.count_tab]
  let g (d : {d // onPorts sock f d = sock x i}) : {a // f a = x} := ⟨d.1.1,(h _ _ d.2).1⟩
  refine Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)
  · intro d e a
    exact Subtype.ext (Prod.ext (congrArg Subtype.val a) ((h _ _ d.2).2.trans (h _ _ e.2).2.symm))
  rintro ⟨v,hv⟩
  exact ⟨⟨(v,i),by simp [onPorts,hv]⟩,rfl⟩

lemma Bal.count_eq [DecidableEq X] {sock : X → Port → Socket K} {m : Multiset X}
    (h : Bal sock m) {x y : X} {i j : Port}
    (a : ∀ z p, sock z p = sock x i → z = x ∧ p = i)
    (g : ∀ z p, sock z p = sock y j → z = y ∧ p = j)
    (e : sock y j = (sock x i).swap) : m.count x = m.count y := by
  rw [← sockets_count m a,← sockets_count m g,e,inBal_count.mp h]

def Socket.pair {K L : Type} (s : Socket K) (t : Socket L) : Socket (K × L) :=
  ((s.1,t.1),(s.2,t.2))
lemma Socket.pair_swap {K L : Type} {a c : Socket K} {b d : Socket L} :
    pair a b = (pair c d).swap ↔ a = c.swap ∧ b = d.swap := by
  simp only [pair,Prod.swap,Prod.ext_iff]
  tauto

end SumProductProof

end

