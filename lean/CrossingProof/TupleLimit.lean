import CrossingProof.TupleIdentities
import CrossingProof.JointVolume
import CrossingProof.ExactRefinement

/- Chapter 8. §8.4. The volume estimate applies to every accepted output regardless of cancellation. Project away the numerical states to transfer the estimate to full records. -/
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

lemma bound_next (hw : 0 < w)
    (ht : 4*p.a*p.K * ∑ i, b i ≤ N) (z : Choices A P)
    (ha : (p.gate w N G).Accept j (bill (nextTuple A P z))) :
    p.a * volume p.q (nextTuple A P z) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (nextTuple A P z)) := by
  obtain ⟨_,v,k⟩ := (accept_next P h z).mp ha
  rw [volume_next,bill_next P h,p.exponent_sum,sum_cost]
  exact p.joint_shrink (fun s => (desc P s).mass p.q)
    (fun s => (desc P s).k) (fun s => (desc P s).terms)
    (fun s => (alt A P s (z s)).mass p.q)
    (G.exponent j (bill c)) (fun s => (alt A P s (z s)).e)
    hw ((parts_le P).trans v) (by rwa [sum_mass]) ((arity P).trans v)
    (by rwa [sum_terms]) k (fun s => ((h s.1).alt _ (z s)).lower)
    (fun s => ((h s.1).alt _ (z s)).shrink)

lemma bounds (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N)
    (u : Fiber A c) (ha : (p.gate w N G).Accept j (bill (fun i => (u i).1))) :
    p.a * volume p.q (fun i => (u i).1) ≤ N ∧
      -(p.depth w N : ℤ) ≤ (p.gate w N G).exponent j (bill (fun i => (u i).1)) := by
  let Q i := choice (exhibit (c i))
  obtain ⟨z,rfl⟩ := (equiv A Q).surjective u
  exact bound_next Q h hw ht z ha

lemma budgeted (hw : 0 < w) (ht : 4*p.a*p.K * ∑ i, b i ≤ N) {N' : ℕ}
    (hf : N ≤ p.a*N') (hd : p.depth w N ≤ S) :
    Budgeted (fun i => (A i).output.full) (p.gate w N G) x j p.q N'
      (fun e => -(S:ℤ) ≤ e) := by
  intro u
  let pr i := (A i).output.proj
  rw [← volume_proj pr,← bill_proj pr]
  intro ha
  let v i := (pr i).cfg (u i)
  let old i := (A i).back (v i)
  obtain ⟨a,m⟩ := bounds h hw ht (c:=old) (fun i => ⟨v i,rfl⟩) ha
  exact ⟨Nat.le_of_mul_le_mul_left (a.trans hf) p.apos,le_trans (by omega) m⟩

end SumProductProof.Grammar.Step

end

