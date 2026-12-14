import CrossingProof.LiftFiber
import CrossingProof.Volume

/- Chapter 8. §8.4. If the hidden data are forced over every presentation then forgetting them is a bijection. Preserving weights gives exact equality of all bundle values. -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section
open Classical
namespace SumProductProof

open Function
variable {b : ℕ} {D : Type}

lemma Knit.Proj.bijective_cfg {U L : Knit b D} (p : U.Proj L) {x : Fin b → Bool}
    (h : ∀ (V : Type) [Finite V] (G : Map V) (f : V → L.R),
      L.Valid x (Multiset.tab f) → G.Match (onPorts L.sock f) →
      ∃! g, (∀ v, p.forget (g v) = f v) ∧ G.Match (onPorts U.sock g)) :
    Bijective (p.cfg (x:=x)) := by
  have single (c : L.Cfg x) : ∃! u, p.cfg u = c := by
    obtain ⟨V,_,f,hf⟩ := Multiset.exists_tab c.rows
    obtain ⟨G,hm⟩ := c.valid.exists_match hf
    obtain ⟨e,_⟩ := p.equiv_fiber c hf hm
    have valid : L.Valid x (Multiset.tab f) := hf.symm ▸ c.valid
    obtain ⟨g,hg,uniq⟩ := h V G f valid hm
    let z := e ⟨g,hg⟩
    refine ⟨z.val,z.property,?_⟩
    intro y hy
    have eq : e.symm ⟨y,hy⟩ = ⟨g,hg⟩ := Subtype.ext (uniq _ (e.symm ⟨y,hy⟩).2)
    exact congrArg Subtype.val ((e.apply_symm_apply ⟨y,hy⟩).symm.trans (congrArg e eq))
  exact ⟨fun _ _ h => (single _).unique h rfl,fun c => (single c).exists⟩

structure Kit.Refines (U L : Kit b D) extends U.toKnit.Proj L.toKnit where
  wt : ∀ r, L.wt (forget r) = U.wt r
  bijective : ∀ x, Bijective (toProj.cfg (x:=x))

@[simp] lemma Kit.Refines.weight_map {U L : Kit b D} (p : U.Refines L) (m : Multiset U.R) :
    L.weight (m.map p.forget) = U.weight m := by simp [Kit.weight,p.wt]

section Bundle
variable {I : Type} [Fintype I] {b : I → ℕ} {x : ∀ i, Fin (b i) → Bool}
variable {G : CostGate D} {j : ℤ} {q N : ℕ} {P : ℤ → Prop}

lemma Kit.Refines.value {U L : ∀ i, Kit (b i) D} (p : ∀ i, (U i).Refines (L i))
    (C : CostGate D) (x : ∀ i, Fin (b i) → Bool) (j : ℤ) :
    bundleValue U C x j = bundleValue L C x j := by
  unfold bundleValue
  apply Fintype.sum_equiv (Equiv.piCongrRight fun i => Equiv.ofBijective _ ((p i).bijective (x i)))
  intro c
  simp
namespace Grammar
variable {U L : ∀ i, Knit (b i) D} (p : ∀ i, (U i).Proj (L i))
lemma volume_proj (q : ℕ) (u : ∀ i, (U i).Cfg (x i)) :
    volume q (fun i => (p i).cfg (u i)) = volume q u := by simp [volume]
lemma bill_proj (u : ∀ i, (U i).Cfg (x i)) :
    bill (fun i => (p i).cfg (u i)) = bill u := by simp [bill]
lemma Budgeted.of_proj {U L : ∀ i, Kit (b i) D} (h : Budgeted L G x j q N P)
    (p : ∀ i, (U i).toKnit.Proj (L i).toKnit) : Budgeted U G x j q N P := by
  intro u
  rw [← volume_proj p,← bill_proj p]
  exact h _
end Grammar
end Bundle

end SumProductProof

end

