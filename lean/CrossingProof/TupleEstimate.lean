import CrossingProof.TupleIdentities
import CrossingProof.JointWeight
import CrossingProof.TableSize

/- Chapter 8. §8.4. The total numerical estimate at a fixed old tuple, including all choices even if no old numerical realization existed. -/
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

include P in
lemma fiber (hw : 0 < w) (hg : GateOK G S)
    (ha : G.Accept j (bill c)) (hv : volume p.q c ≤ N) :
    Near (err (4*patchBits w*N))
      (G.coeff j (bill c) * ((∏ i, (L i).weight (c i) : ℤ) : ℝ))
      (∑ u : Fiber A c, (p.gate w N G).coeff j (bill (fun i => (u i).1)) *
        ((∏ i, (A i).output.weight (u i).1 : ℤ) : ℝ)) := by
  rw [← (equiv A P).sum_comp]
  change Near _ _ (∑ z : Choices A P, (p.gate w N G).coeff j (bill (nextTuple A P z)) *
    ((∏ i, (A i).output.weight (nextTuple A P z i) : ℤ) : ℝ))
  simp_rw [bill_next P h,weight_next P h]
  rw [weight_old P h,← sum_cost P]
  exact p.joint_value (J:=J A P) (Y:=Data P w)
    (fun s => (desc P s).cost) (fun s => (desc P s).mass p.q)
    (fun s t => (alt A P s t).e)
    (fun y s => (desc P s).value ((y s.1).get s.2))
    (fun y s t => (alt A P s t).value ((y s.1).get s.2)) hw hg
    (by rwa [sum_cost]) (by rwa [sum_mass]) ((parts_le P).trans hv)
    (data_count P hv) (fun s => (h s.1).factor_count _)
    (fun _ s => (h s.1).factor_old ..) (fun _ s _ => (h s.1).factor_alt ..)
    (fun _ s => (h s.1).exact_expansion ..)

end SumProductProof.Grammar.Step

end

