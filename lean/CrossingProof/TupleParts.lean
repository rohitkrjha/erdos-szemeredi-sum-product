import CrossingProof.ChoosePatches
import CrossingProof.Volume

/- Chapter 8. §8.4. Index all parts by the panel occurrence and the part within that occurrence. The product of the per-panel bijections describes all expansions simultaneously. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open Classical
namespace SumProductProof.Grammar.Step

open CutDeck
variable {p : Params} {D I : Type} {b : I → ℕ}
    {L : ∀ i, CutDeck (b i) D p.rate p.K}
    (A : ∀ i, (L i).Catalog (Extended D)) {x : ∀ i, Fin (b i) → Bool}

abbrev Fiber (c : ∀ i, (L i).Cfg (x i)) := ∀ i, {u // (A i).back u = c i}
variable {c : ∀ i, (L i).Cfg (x i)} (P : ∀ i, (L i).Exhibit (c i))

abbrev Parts := Σ i, (P i).I
abbrev desc (s : Parts P) := (P s.1).d s.2
abbrev J (s : Parts P) := (A s.1).J (desc P s)
abbrev Choices := ∀ s, J A P s
abbrev alt (s : Parts P) (t : J A P s) := (A s.1).alt _ t
abbrev nextTuple (z : Choices A P) (i : I) := (A i).expand (P i) (fun s => z ⟨i,s⟩)
abbrev Data (w : ℕ) := ∀ i, (P i).Data (p.bits w)

def equiv : Choices A P ≃ Fiber A c :=
  (Equiv.piCurry (fun i s => J A P ⟨i,s⟩)).trans
    (Equiv.piCongrRight fun i => (A i).equiv (P i))

variable {w Z n N S : ℕ} {G : CostGate D} {j : ℤ} [Fintype I]

lemma parts_le : Fintype.card (Parts P) ≤ volume p.q c := by
  rw [Fintype.card_sigma]
  exact (Finset.sum_le_sum fun i _ => (P i).parts).trans (size_le_volume p.qpos c)
lemma sum_mass : ∑ s, (desc P s).mass p.q = volume p.q c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).mass p.q
lemma sum_cost : ∑ s, (desc P s).cost = bill c := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).cost
lemma sum_terms : ∑ s, (desc P s).terms = ∑ i, b i := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (P i).terms
lemma arity : p.rate * ∑ s, (desc P s).k ≤ volume p.q c := by
  rw [Fintype.sum_sigma,Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => (P i).bound).trans (size_le_volume p.qpos c)
lemma data_count (h : volume p.q c ≤ N) : Fintype.card (Data P w) ≤ 2^(2*p.bits w*N) := by
  rw [Fintype.card_pi]
  apply (Finset.prod_le_prod fun i _ => (P i).data_card (p.bits w)).trans
  rw [Finset.prod_pow_eq_pow_sum,← Finset.mul_sum]
  have a := (Nat.le_mul_of_pos_left _ p.rate_pos).trans ((arity P).trans h)
  rw [Fintype.sum_sigma] at a
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ a)

lemma volume_next (z : Choices A P) :
    volume p.q (nextTuple A P z) = ∑ s, (alt A P s (z s)).mass p.q := by
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (A i).mass (P i) p.q (fun s => z ⟨i,s⟩)

end SumProductProof.Grammar.Step

end

