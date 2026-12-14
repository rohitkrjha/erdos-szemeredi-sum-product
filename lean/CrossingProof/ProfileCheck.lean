import CrossingProof.ProfileData
import CrossingProof.AssemblyEdges

/- Chapter 8. §8.4. An assembly can be tested before choosing any numerical states. The certificate forces a root to exist, so the upper bound of one root gives uniqueness. -/
set_option autoImplicit false
set_option maxHeartbeats 1360000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Reset

open Function
variable {b : ℕ} {D : Type} {rate K w Z n : ℕ}
variable [NeZero b] {U : Kit b D} (p : Reset U rate K w Z n)

variable {V : Type} {G : Map V} {f : V → p.Tile} (hm : G.Match (onPorts p.sock f))
include hm
lemma realize (v : V) : (f v).val = G.env (fun u => (f u).val.self) v :=
  (Map.match_env (e:=fun v => (f v).val)).mp hm v

lemma pass (v : V) : p.test (G.env (fun u => (f u).val.self) v) :=
  (p.realize hm v) ▸ (f v).property

lemma sound [Finite V] (hne : Nonempty V)
    (hr : ((Multiset.tab f).map p.terminal).count (some 0) ≤ 1) :
    (Injective (onPorts p.sock f) ∧ G.Panel (p.terminal ∘ f)) ∧
    Injective (p.name ∘ f) ∧ Cut G (p.name ∘ f) (p.part ∘ f) rate K ∧ Nat.card V ≤ n := by
  let t := p.terminal ∘ f
  let c (v : V) := (f v).val.self.2.1
  have ok (v : V) : p.cert.test (G.env (fun u => (t u,c u)) v) := (p.pass hm v).1
  have root : ∃! v, t v = some 0 := by
    obtain ⟨v,h⟩ := p.cert.rooted G t c ok (choice hne)
    refine ⟨v,h,?_⟩
    rw [Multiset.map_tab,Multiset.count_tab,Finite.card_le_one_iff_subsingleton] at hr
    intro u e
    exact congrArg Subtype.val (hr.1 ⟨u,e⟩ ⟨v,h⟩)
  obtain ⟨a,i,m⟩ := p.cert.sound G t root c ok
  have cut := p.sep.cut G (p.name ∘ f) i (fun u => (f u).val.self.2.2) (fun u => (p.pass hm u).2)
  refine ⟨⟨?_,a⟩,i,cut,m⟩
  intro d e h
  exact Prod.ext (i (congrArg (fun s => p.cert.name s.1.1.2.1) h))
    (congrArg (fun s => s.1.2) h)

end SumProductProof.Grammar.Reset

end

