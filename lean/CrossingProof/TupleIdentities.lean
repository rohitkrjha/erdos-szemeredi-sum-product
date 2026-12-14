import CrossingProof.TupleParts

/- Chapter 8. §8.4. Write all acceptance tests and both contractions over the same set of parts and the same set of exterior assignments. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Step

open CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D)) {x : ∀ i, Fin (b i) → Bool}
variable {c : ∀ i, (L i).Cfg (x i)} (P : ∀ i, (L i).Exhibit (c i))
variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]
variable {A} (h : ∀ i, p.Correct w Z n G (A i))
include h

lemma bill_next (z : Choices A P) : bill (nextTuple A P z) =
    ∑ s, p.tariff w G (desc P s).cost ((desc P s).mass p.q) (alt A P s (z s)).e := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ((A i).cost (P i) (fun s => z ⟨i,s⟩)).trans
    (Finset.sum_congr rfl fun _ _ => (h i).charge ..)
lemma accept_next (z : Choices A P) :
    (p.gate w N G).Accept j (bill (nextTuple A P z)) ↔
      G.Accept j (bill c) ∧ volume p.q c ≤ N ∧
      Clip p.B p.L (patchBits w) N (G.exponent j (bill c)) (fun s => (alt A P s (z s)).e) := by
  rw [bill_next P h,p.accept_sum,sum_mass,sum_cost]

lemma weight_old : ∏ i, (L i).weight (c i) =
    ∑ y : Data P w, ∏ s, (desc P s).value ((y s.1).get s.2) := by
  simp_rw [fun i => (P i).weight (p.wide (h i).ready)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

lemma weight_next (z : Choices A P) :
    ∏ i, (A i).output.weight (nextTuple A P z i) =
      ∑ y : Data P w, ∏ s, (alt A P s (z s)).value ((y s.1).get s.2) := by
  simp_rw [nextTuple,fun i => (A i).weight (P i) (fun d l => ((h i).alt d l).small)]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.prod_sigma]

lemma descend (u : Fiber A c) (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    G.Accept j (bill c) ∧ volume p.q c ≤ N := by
  let Q i := choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A Q).surjective u
  obtain ⟨a,g,_⟩ := (accept_next Q h z).mp ha
  exact ⟨a,g⟩

end SumProductProof.Grammar.Step

end

